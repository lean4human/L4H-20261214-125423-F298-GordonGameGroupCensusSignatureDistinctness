import Target

private def derivedPair (G : CensusGroup) (other : Fin G.order) : Set (Fin G.order) :=
  {x | x = G.identity ∨ x = other}

private def censusInverse (G : CensusGroup) (x : Fin G.order) : Fin G.order :=
  ((List.finRange G.order).find? (fun y => G.advance x y == G.identity)).getD G.identity

private theorem inverse_eq_computed (G : CensusGroup) (valid : G.IsValid)
    {a c d : Fin G.order} (witness : G.IsInverse a c) (computed : G.IsInverse a d) :
    c = d := by
  exact calc
    c = G.advance c G.identity := (valid.1 c).2.symm
    _ = G.advance c (G.advance a d) := by rw [computed.1]
    _ = G.advance (G.advance c a) d := (valid.2.1 _ _ _).symm
    _ = d := by rw [witness.2, (valid.1 d).1]

private theorem derived_eq_pair (G : CensusGroup) (other : Fin G.order)
    (valid : G.IsValid) (computed : ∀ a, G.IsInverse a (censusInverse G a))
    (mul_closed : ∀ a b, a ∈ derivedPair G other → b ∈ derivedPair G other →
      G.advance a b ∈ derivedPair G other)
    (inv_closed : ∀ a, a ∈ derivedPair G other →
      censusInverse G a ∈ derivedPair G other)
    (comm_closed : ∀ a b, G.advance (G.advance (G.advance a b) (censusInverse G a))
      (censusInverse G b) ∈ derivedPair G other)
    (witness : G.Commutator other) :
    G.derived = derivedPair G other := by
  apply Set.Subset.antisymm
  · refine Set.sInter_subset_of_mem ?_
    refine ⟨⟨Or.inl rfl, ?_, ?_⟩, ?_⟩
    · intro a ha b hb
      exact mul_closed a b ha hb
    · intro a ha b hb
      rw [inverse_eq_computed G valid hb (computed a)]
      exact inv_closed a ha
    · rintro x ⟨a,b,c,d,hc,hd,rfl⟩
      rw [inverse_eq_computed G valid hc (computed a), inverse_eq_computed G valid hd (computed b)]
      exact comm_closed a b
  · intro x hx
    rw [CensusGroup.derived, Set.mem_sInter]
    intro S hS
    rcases hx with h | h
    · exact h ▸ hS.1.1
    · exact h ▸ hS.2 witness

private theorem orderModulo_eq_of_first_hit (G : CensusGroup) (x : Fin G.order)
    (S : Set (Fin G.order)) (k : ℕ) (positive : 0 < k)
    (hit : G.power x k ∈ S) (before : ∀ j, 0 < j → j < k → G.power x j ∉ S) :
    G.orderModulo x S = k := by
  unfold CensusGroup.orderModulo
  exact le_antisymm (Nat.sInf_le ⟨positive,hit⟩) (le_csInf ⟨k,positive,hit⟩ fun j hj => by
    by_contra! h
    exact before j hj.1 h hj.2)


private theorem derivedRow37 : censusRow37.group.derived = derivedPair censusRow37.group (8 : Fin 16) := by
  let G : CensusGroup := censusRow37.group
  let other : Fin 16 := 8
  apply derived_eq_pair
  · unfold CensusGroup.IsValid
    decide +kernel
  · simp only [CensusGroup.IsInverse]
    decide +kernel
  · have closed : ∀ a b : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (b.val = G.identity.val ∨ b.val = other.val) →
        (G.advance a b).val = G.identity.val ∨ (G.advance a b).val = other.val := by
      unfold G other
      decide +kernel
    intro a b ha hb
    exact (closed a b (ha.imp (congrArg Fin.val) (congrArg Fin.val))
      (hb.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (censusInverse G a).val = G.identity.val ∨ (censusInverse G a).val = other.val := by
      unfold G other
      decide +kernel
    intro a ha
    exact (closed a (ha.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a b : Fin 16,
        let x := G.advance (G.advance (G.advance a b) (censusInverse G a))
          (censusInverse G b)
        x.val = G.identity.val ∨ x.val = other.val := by
      unfold G other
      decide +kernel
    intro a b
    exact (closed a b).imp Fin.ext Fin.ext
  · refine ⟨(1 : Fin 16), (4 : Fin 16), (3 : Fin 16), (12 : Fin 16), ?_, ?_, ?_⟩
    · change G.IsInverse (1 : Fin 16) (3 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · change G.IsInverse (4 : Fin 16) (12 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · rfl


private theorem derivedRow39 : censusRow39.group.derived = derivedPair censusRow39.group (8 : Fin 16) := by
  let G : CensusGroup := censusRow39.group
  let other : Fin 16 := 8
  apply derived_eq_pair
  · unfold CensusGroup.IsValid
    decide +kernel
  · simp only [CensusGroup.IsInverse]
    decide +kernel
  · have closed : ∀ a b : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (b.val = G.identity.val ∨ b.val = other.val) →
        (G.advance a b).val = G.identity.val ∨ (G.advance a b).val = other.val := by
      unfold G other
      decide +kernel
    intro a b ha hb
    exact (closed a b (ha.imp (congrArg Fin.val) (congrArg Fin.val))
      (hb.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (censusInverse G a).val = G.identity.val ∨ (censusInverse G a).val = other.val := by
      unfold G other
      decide +kernel
    intro a ha
    exact (closed a (ha.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a b : Fin 16,
        let x := G.advance (G.advance (G.advance a b) (censusInverse G a))
          (censusInverse G b)
        x.val = G.identity.val ∨ x.val = other.val := by
      unfold G other
      decide +kernel
    intro a b
    exact (closed a b).imp Fin.ext Fin.ext
  · refine ⟨(2 : Fin 16), (4 : Fin 16), (10 : Fin 16), (12 : Fin 16), ?_, ?_, ?_⟩
    · change G.IsInverse (2 : Fin 16) (10 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · change G.IsInverse (4 : Fin 16) (12 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · rfl


private theorem derivedRow40 : censusRow40.group.derived = derivedPair censusRow40.group (4 : Fin 16) := by
  let G : CensusGroup := censusRow40.group
  let other : Fin 16 := 4
  apply derived_eq_pair
  · unfold CensusGroup.IsValid
    decide +kernel
  · simp only [CensusGroup.IsInverse]
    decide +kernel
  · have closed : ∀ a b : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (b.val = G.identity.val ∨ b.val = other.val) →
        (G.advance a b).val = G.identity.val ∨ (G.advance a b).val = other.val := by
      unfold G other
      decide +kernel
    intro a b ha hb
    exact (closed a b (ha.imp (congrArg Fin.val) (congrArg Fin.val))
      (hb.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (censusInverse G a).val = G.identity.val ∨ (censusInverse G a).val = other.val := by
      unfold G other
      decide +kernel
    intro a ha
    exact (closed a (ha.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a b : Fin 16,
        let x := G.advance (G.advance (G.advance a b) (censusInverse G a))
          (censusInverse G b)
        x.val = G.identity.val ∨ x.val = other.val := by
      unfold G other
      decide +kernel
    intro a b
    exact (closed a b).imp Fin.ext Fin.ext
  · refine ⟨(1 : Fin 16), (2 : Fin 16), (1 : Fin 16), (6 : Fin 16), ?_, ?_, ?_⟩
    · change G.IsInverse (1 : Fin 16) (1 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · change G.IsInverse (2 : Fin 16) (6 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · rfl


private theorem derivedRow41 : censusRow41.group.derived = derivedPair censusRow41.group (12 : Fin 16) := by
  let G : CensusGroup := censusRow41.group
  let other : Fin 16 := 12
  apply derived_eq_pair
  · unfold CensusGroup.IsValid
    decide +kernel
  · simp only [CensusGroup.IsInverse]
    decide +kernel
  · have closed : ∀ a b : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (b.val = G.identity.val ∨ b.val = other.val) →
        (G.advance a b).val = G.identity.val ∨ (G.advance a b).val = other.val := by
      unfold G other
      decide +kernel
    intro a b ha hb
    exact (closed a b (ha.imp (congrArg Fin.val) (congrArg Fin.val))
      (hb.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a : Fin 16, (a.val = G.identity.val ∨ a.val = other.val) →
        (censusInverse G a).val = G.identity.val ∨ (censusInverse G a).val = other.val := by
      unfold G other
      decide +kernel
    intro a ha
    exact (closed a (ha.imp (congrArg Fin.val) (congrArg Fin.val))).imp Fin.ext Fin.ext
  · have closed : ∀ a b : Fin 16,
        let x := G.advance (G.advance (G.advance a b) (censusInverse G a))
          (censusInverse G b)
        x.val = G.identity.val ∨ x.val = other.val := by
      unfold G other
      decide +kernel
    intro a b
    exact (closed a b).imp Fin.ext Fin.ext
  · refine ⟨(1 : Fin 16), (4 : Fin 16), (3 : Fin 16), (4 : Fin 16), ?_, ?_, ?_⟩
    · change G.IsInverse (1 : Fin 16) (3 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · change G.IsInverse (4 : Fin 16) (4 : Fin 16)
      unfold G CensusGroup.IsInverse
      decide +kernel
    · rfl


private def boundedOrder (G : CensusGroup) (allows : Fin G.order → Bool)
    (x : Fin G.order) : ℕ :=
  ((List.range' 1 G.order).find? (fun j => allows (G.power x j))).getD 0

private theorem boundedOrder_sound (G : CensusGroup) (allows : Fin G.order → Bool)
    (S : Set (Fin G.order)) (member : ∀ x, allows x = true ↔ x ∈ S)
    (x : Fin G.order) (positive : 0 < boundedOrder G allows x) :
    G.orderModulo x S = boundedOrder G allows x := by
  unfold boundedOrder at positive ⊢
  cases found : (List.range' 1 G.order).find? (fun j => allows (G.power x j)) with
  | none => simp [found] at positive
  | some k =>
    have witness := List.find?_eq_some_iff_getElem.mp found
    obtain ⟨hit, i, hi, hk, previous⟩ := witness
    have k_eq : i + 1 = k := by
      simpa [Nat.add_comm] using hk
    apply orderModulo_eq_of_first_hit G x S k
    · omega
    · exact (member _).mp hit
    · intro j hj hjk hmem
      have before : j - 1 < i := by omega
      have miss := previous (j - 1) before
      have j_eq : 1 + (j - 1) = j := by omega
      simp only [List.getElem_range', Nat.one_mul, j_eq] at miss
      simp [(member _).mpr hmem] at miss

private def orderIs (G : CensusGroup) (x : Fin G.order) (k : ℕ) : Bool :=
  boundedOrder G (fun y => y.val == G.identity.val) x == k

private def elementCount (G : CensusGroup) (k : ℕ) : ℕ :=
  (List.finRange G.order).countP (fun x => orderIs G x k)

private theorem count_fin_set {n : ℕ} (p : Fin n → Bool) :
    {x | p x = true}.ncard = (List.finRange n).countP p := by
  let items := (List.finRange n).toFinset.filter (fun x => p x)
  have hEq : (items : Set (Fin n)) = {x | p x = true} := by
    ext x
    simp [items]
  rw [← hEq, Set.ncard_coe_finset]
  exact (List.nodup_finRange n).card_eq_countP

private theorem elementCount_correct (G : CensusGroup)
    (positive : ∀ x, 0 < boundedOrder G (fun y => y.val == G.identity.val) x)
    (k : ℕ) : G.orderCounts k = elementCount G k := by
  unfold CensusGroup.orderCounts elementCount
  rw [← count_fin_set]
  congr 1
  ext x
  have orderEq := boundedOrder_sound G (fun y => y.val == G.identity.val) {G.identity}
    (by simp [Fin.val_inj]) x (positive x)
  simp [orderIs, orderEq]
private def elementProfile (G : CensusGroup) : List ℕ :=
  let orders := (List.finRange G.order).map
    (boundedOrder G (fun y => y.val == G.identity.val))
  (List.range' 1 G.order).map (fun k => orders.countP (· == k))

private theorem elementProfile_spec (G : CensusGroup)
    (positive : ∀ x, 0 < boundedOrder G (fun y => y.val == G.identity.val) x) :
    elementProfile G = (List.range' 1 G.order).map G.orderCounts := by
  unfold elementProfile
  apply List.map_congr_left
  intro k _
  simp only [List.countP_map, Function.comp_def]
  exact (elementCount_correct G positive k).symm

private theorem elementProfile_eq_of_counts (G H : CensusGroup)
    (gPositive : ∀ x, 0 < boundedOrder G (fun y => y.val == G.identity.val) x)
    (hPositive : ∀ x, 0 < boundedOrder H (fun y => y.val == H.identity.val) x)
    (size : G.order = H.order) (counts : G.orderCounts = H.orderCounts) :
    elementProfile G = elementProfile H := by
  rw [elementProfile_spec G gPositive, elementProfile_spec H hPositive, counts]
  exact congrArg (fun n => (List.range' 1 n).map H.orderCounts) size

private def commutes (G : CensusGroup) : Bool :=
  (List.finRange G.order).all (fun x => (List.finRange G.order).all
    (fun y => (G.advance x y).val == (G.advance y x).val))

private theorem commutes_correct (G : CensusGroup) : commutes G = true ↔ G.IsAbelian := by
  simp [commutes, CensusGroup.IsAbelian, Fin.val_inj]

private def censusAt (i : Fin fixedCensus.length) : CensusGroup :=
  (fixedCensus.get i).group

private theorem ordersExist : ∀ i : Fin fixedCensus.length, ∀ x : Fin (censusAt i).order,
    0 < boundedOrder (censusAt i) (fun y => y.val == (censusAt i).identity.val) x := by
  decide +kernel

private def recordedProfiles : List (Bool × List ℕ) := [
  (true, [1, 1]),
  (true, [1, 0, 2]),
  (true, [1, 1, 0, 2]),
  (true, [1, 3, 0, 0]),
  (true, [1, 0, 0, 0, 4]),
  (true, [1, 1, 2, 0, 0, 2]),
  (false, [1, 3, 2, 0, 0, 0]),
  (true, [1, 0, 0, 0, 0, 0, 6]),
  (true, [1, 1, 0, 2, 0, 0, 0, 4]),
  (true, [1, 3, 0, 4, 0, 0, 0, 0]),
  (true, [1, 7, 0, 0, 0, 0, 0, 0]),
  (false, [1, 5, 0, 2, 0, 0, 0, 0]),
  (false, [1, 1, 0, 6, 0, 0, 0, 0]),
  (true, [1, 0, 2, 0, 0, 0, 0, 0, 6]),
  (true, [1, 0, 8, 0, 0, 0, 0, 0, 0]),
  (true, [1, 1, 0, 0, 4, 0, 0, 0, 0, 4]),
  (false, [1, 5, 0, 0, 4, 0, 0, 0, 0, 0]),
  (true, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]),
  (true, [1, 1, 2, 2, 0, 2, 0, 0, 0, 0, 0, 4]),
  (true, [1, 3, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0]),
  (false, [1, 7, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0]),
  (false, [1, 1, 2, 6, 0, 2, 0, 0, 0, 0, 0, 0]),
  (false, [1, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12]),
  (true, [1, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6]),
  (false, [1, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]),
  (true, [1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8]),
  (true, [1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 9, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 1, 0, 10, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 5, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 11, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]),
  (true, [1, 1, 2, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6]),
  (true, [1, 1, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 9, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 3, 8, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18]),
  (true, [1, 1, 0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]),
  (true, [1, 3, 0, 0, 4, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 11, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 1, 0, 10, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (false, [1, 5, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12]),
  (false, [1, 0, 14, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (true, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]),
  (false, [1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]

private theorem profilesChecked : ∀ i : Fin fixedCensus.length,
    (commutes (censusAt i), elementProfile (censusAt i)) = recordedProfiles[i.val]! := by
  decide +kernel

private theorem profileCollisions : ∀ i j : Fin fixedCensus.length,
    recordedProfiles[i.val]! = recordedProfiles[j.val]! →
    i.val = j.val ∨
    (i.val = 36 ∧ j.val = 38) ∨ (i.val = 38 ∧ j.val = 36) ∨
    (i.val = 39 ∧ j.val = 40) ∨ (i.val = 40 ∧ j.val = 39) := by
  decide +kernel
private def pairMember (G : CensusGroup) (other x : Fin G.order) : Bool :=
  x.val == G.identity.val || x.val == other.val

private theorem pairMember_correct (G : CensusGroup) (other x : Fin G.order) :
    pairMember G other x = true ↔ x ∈ derivedPair G other := by
  simp [pairMember, derivedPair, Fin.val_inj]

private def pairCoset (G : CensusGroup) (other a x : Fin G.order) : Bool :=
  (G.advance a G.identity).val == x.val || (G.advance a other).val == x.val

private theorem pairCoset_correct (G : CensusGroup) (other : Fin G.order)
    (derived_eq : G.derived = derivedPair G other) (a x : Fin G.order) :
    pairCoset G other a x = true ↔ x ∈ G.coset a := by
  simp only [pairCoset, Bool.or_eq_true, beq_iff_eq, Fin.val_inj,
    CensusGroup.coset, Set.mem_ofPred_eq, derived_eq, derivedPair]
  constructor
  · rintro (h | h)
    · exact ⟨G.identity, Or.inl rfl, h⟩
    · exact ⟨other, Or.inr rfl, h⟩
  · rintro ⟨b, h | h, hbx⟩
    · exact Or.inl (h ▸ hbx)
    · exact Or.inr (h ▸ hbx)

private def samePairCoset (G : CensusGroup) (other a b : Fin G.order) : Bool :=
  (List.finRange G.order).all (fun x => pairCoset G other a x == pairCoset G other b x)

private theorem samePairCoset_correct (G : CensusGroup) (other : Fin G.order)
    (derived_eq : G.derived = derivedPair G other) (a b : Fin G.order) :
    samePairCoset G other a b = true ↔ G.coset a = G.coset b := by
  simp only [samePairCoset, List.all_eq_true, beq_iff_eq, List.mem_finRange, true_implies]
  constructor
  · intro agree
    ext x
    simp only [← pairCoset_correct G other derived_eq, agree x]
  · intro agree x
    apply Bool.eq_iff_iff.mpr
    simp only [pairCoset_correct G other derived_eq, agree]

private def isPairLeader (G : CensusGroup) (other a : Fin G.order) : Bool :=
  (List.finRange G.order).all (fun b => !(decide (b < a) && samePairCoset G other b a))

private theorem isPairLeader_correct (G : CensusGroup) (other : Fin G.order)
    (derived_eq : G.derived = derivedPair G other) (a : Fin G.order) :
    isPairLeader G other a = true ↔ a ∈ G.cosetLeaders := by
  constructor
  · intro valid b hlt heq
    have checked := List.all_eq_true.mp valid b (List.mem_finRange b)
    simp [hlt, (samePairCoset_correct G other derived_eq b a).mpr heq] at checked
  · intro minimal
    apply List.all_eq_true.mpr
    intro b _
    by_cases hlt : b < a
    · have miss : samePairCoset G other b a = false := by
        cases checked : samePairCoset G other b a with
        | false => rfl
        | true => exact False.elim (minimal b hlt
            ((samePairCoset_correct G other derived_eq b a).mp checked))
      simp [hlt, miss]
    · simp [hlt]

private def quotientCount (G : CensusGroup) (other : Fin G.order) (k : ℕ) : ℕ :=
  (List.finRange G.order).countP (fun x =>
    isPairLeader G other x && (boundedOrder G (pairMember G other) x == k))

private theorem quotientCount_correct (G : CensusGroup) (other : Fin G.order)
    (derived_eq : G.derived = derivedPair G other)
    (positive : ∀ x, 0 < boundedOrder G (pairMember G other) x)
    (k : ℕ) : G.quotientOrderCounts k = quotientCount G other k := by
  unfold CensusGroup.quotientOrderCounts quotientCount
  rw [← count_fin_set]
  congr 1
  ext x
  have orderEq := boundedOrder_sound G (pairMember G other) G.derived
    (by simp [pairMember_correct, derived_eq]) x (positive x)
  simp [isPairLeader_correct G other derived_eq, orderEq]

private theorem quotientRow37 : censusRow37.group.quotientOrderCounts 4 = 4 := by
  rw [quotientCount_correct _ (8 : Fin 16) derivedRow37]
  · decide +kernel
  · decide +kernel

private theorem quotientRow39 : censusRow39.group.quotientOrderCounts 4 = 0 := by
  rw [quotientCount_correct _ (8 : Fin 16) derivedRow39]
  · decide +kernel
  · decide +kernel

private theorem quotientRow40 : censusRow40.group.quotientOrderCounts 4 = 0 := by
  rw [quotientCount_correct _ (4 : Fin 16) derivedRow40]
  · decide +kernel
  · decide +kernel

private theorem quotientRow41 : censusRow41.group.quotientOrderCounts 4 = 4 := by
  rw [quotientCount_correct _ (12 : Fin 16) derivedRow41]
  · decide +kernel
  · decide +kernel
private theorem quotientAt (i j : Fin fixedCensus.length) (h : i.val = j.val) :
    (censusAt i).quotientOrderCounts 4 = (censusAt j).quotientOrderCounts 4 :=
  congrArg (fun k => (censusAt k).quotientOrderCounts 4) (Fin.ext h)

theorem wishpool_solution : wishpool_target_prop := by
  intro i j
  change (censusAt i).order = (censusAt j).order →
    (censusAt i).EqualSignatures (censusAt j) → i = j
  intro sameOrder sameSignature
  have sameAbelian : commutes (censusAt i) = commutes (censusAt j) :=
    Bool.eq_iff_iff.mpr ((commutes_correct _).trans
      (sameSignature.1.trans (commutes_correct _).symm))
  have sameProfile := elementProfile_eq_of_counts _ _ (ordersExist i) (ordersExist j)
    sameOrder sameSignature.2.2.1
  have sameRecorded : recordedProfiles[i.val]! = recordedProfiles[j.val]! := by
    rw [← profilesChecked i, ← profilesChecked j, sameAbelian, sameProfile]
  have sameQuotient := congrFun sameSignature.2.2.2.2.2 4
  rcases profileCollisions i j sameRecorded with heq | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact Fin.ext heq
  · have left := (quotientAt i (⟨36, by decide +kernel⟩ : Fin fixedCensus.length) hi).trans quotientRow37
    have right := (quotientAt j (⟨38, by decide +kernel⟩ : Fin fixedCensus.length) hj).trans quotientRow39
    omega
  · have left := (quotientAt i (⟨38, by decide +kernel⟩ : Fin fixedCensus.length) hi).trans quotientRow39
    have right := (quotientAt j (⟨36, by decide +kernel⟩ : Fin fixedCensus.length) hj).trans quotientRow37
    omega
  · have left := (quotientAt i (⟨39, by decide +kernel⟩ : Fin fixedCensus.length) hi).trans quotientRow40
    have right := (quotientAt j (⟨40, by decide +kernel⟩ : Fin fixedCensus.length) hj).trans quotientRow41
    omega
  · have left := (quotientAt i (⟨40, by decide +kernel⟩ : Fin fixedCensus.length) hi).trans quotientRow41
    have right := (quotientAt j (⟨39, by decide +kernel⟩ : Fin fixedCensus.length) hj).trans quotientRow40
    omega
