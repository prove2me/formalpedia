-- Prove2me | solution 1 for P06_ExactFourOptimalPairingResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:43:14.607496+00:00
-- url     : https://prove2.me/submissions/e9e1faff-818b-498b-904f-b6f156f5ed30

import Definitions.hex_ea.hex_6a.Def_P06_ExactFourOptimalPairingModel
theorem continuation_range_constant_sum (n c : Nat) :
    ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [ih, Nat.succ_mul]

theorem continuation_cyclic_mixed_stream_count (F H i : Nat) :
    (cyclicMixedStream F H).count i =
      (H / F) * (if i < F then 1 else 0) +
        (if i < H % F then 1 else 0) := by
  simp only [cyclicMixedStream, List.count_append, List.count_flatMap]
  have hRange : (List.range F).count i = if i < F then 1 else 0 := by
    simp [List.count_range]
  change ((List.range (H / F)).map
    (fun _ => (List.range F).count i)).sum +
      (List.range (H % F)).count i = _
  rw [hRange, continuation_range_constant_sum]
  simp [List.count_range]


/-- When `L ≤ 4`, the cyclic mixed-slot stream uses every fresh variable at
least `4 - L` times. This is the uniform arithmetic argument; it does not
assume any parity of `L`. -/
theorem cyclic_mixed_stream_min_count_of_slots
    (F H L : Nat) (hF : 3 ≤ F) (hL : L ≤ 4)
    (hSlots : H + 3 * L = 4 * F) (v : Nat) (hv : v < F) :
    4 - L ≤ (cyclicMixedStream F H).count v := by
  have hfour : (4 - L) + L = 4 := Nat.sub_add_cancel hL
  have hFsub : (F - 3) + 3 = F := Nat.sub_add_cancel (by omega)
  have hfactor :
      (4 - L) * F + L * (F - 3) + 3 * L = 4 * F := by
    calc
      (4 - L) * F + L * (F - 3) + 3 * L =
          (4 - L) * F + L * ((F - 3) + 3) := by
        rw [Nat.mul_add, Nat.mul_comm L 3]
        omega
      _ = ((4 - L) + L) * F := by rw [hFsub, ← Nat.add_mul]
      _ = 4 * F := by rw [hfour]
  have hproduct : (4 - L) * F ≤ H := by
    have heq : H + 3 * L =
        (4 - L) * F + L * (F - 3) + 3 * L := hSlots.trans hfactor.symm
    omega
  have hdiv : 4 - L ≤ H / F := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < F)).2
    exact hproduct
  rw [continuation_cyclic_mixed_stream_count]
  simp only [if_pos hv]
  omega

/-- Uniform cyclic residual cap: for `F ≥ 3`, every variable's unused
capacity is at most `L` whenever the total slot equation holds. -/
theorem cyclic_residual_count_le_uniform
    (F H L v : Nat) (hF : 3 ≤ F)
    (hSlots : H + 3 * L = 4 * F) (hv : v < F) :
    4 - (cyclicMixedStream F H).count v ≤ L := by
  by_cases hBig : 4 ≤ L
  · omega
  · have hSmall : L ≤ 4 := by omega
    have hMin := cyclic_mixed_stream_min_count_of_slots F H L hF hSmall hSlots v hv
    omega

#print axioms cyclic_mixed_stream_min_count_of_slots
#print axioms cyclic_residual_count_le_uniform
/-- Consecutive positions in the cyclic fresh-slot stream name distinct
variables when at least two fresh variables are available. -/
theorem consecutive_fresh_stream_slots_distinct
    (F t : Nat) (hF : 2 ≤ F) :
    t % F ≠ (t + 1) % F := by
  have hnext : (t + 1) % F = (t % F + 1) % F := by
    rw [← Nat.mod_add_mod t F 1]
  have hrange : t % F < F := Nat.mod_lt t (by omega)
  by_cases hwrap : t % F + 1 < F
  · rw [hnext, Nat.mod_eq_of_lt hwrap]
    omega
  · have htop : t % F + 1 = F := by omega
    rw [hnext, htop, Nat.mod_self]
    have hpositive : 0 < t % F := by omega
    omega

/-- Slot-count identity for `P` double-old mixed clauses and the remaining
single-old clauses. `H` is precisely the fresh-slot stream length. -/
theorem mixed_fresh_slot_count (D P H : Nat) (hP : 2 * P ≤ D)
    (hH : H = P + 2 * (D - 2 * P)) :
    H = 2 * D - 3 * P := by
  omega

#print axioms consecutive_fresh_stream_slots_distinct
#print axioms mixed_fresh_slot_count
def MixedFreshSlotRangeStatement (P S F H : Nat) : Prop :=
    (∀ p, p < P → p < H) ∧
    (∀ s, s < S →
      P + 2 * s < H ∧ P + 2 * s + 1 < H ∧
      (P + 2 * s) % F ≠ (P + 2 * s + 1) % F)

/-- Mixed clauses consume one fresh slot for each two-old clause and two
consecutive slots for each one-old clause; the latter never repeats a fresh
variable when `F ≥ 2`. -/
theorem mixed_fresh_slot_ranges
    (P S F H : Nat) (hSlots : H = P + 2 * S) (hF : 2 ≤ F) :
    MixedFreshSlotRangeStatement P S F H := by
  constructor
  · intro p hp
    omega
  · intro s hs
    have hleft : P + 2 * s < H := by omega
    have hright : P + 2 * s + 1 < H := by omega
    have hdistinct :=
      consecutive_fresh_stream_slots_distinct F (P + 2 * s) hF
    exact ⟨hleft, hright, by simpa using hdistinct⟩

/-- If `P` old-pair clauses and `S` old-single clauses consume all `D` old
stubs, their mixed fresh-slot count is exactly `2D - 3P`. -/
theorem mixed_fresh_slot_count_from_old_budget
    (D P S H : Nat) (hOld : D = 2 * P + S)
    (hSlots : H = P + 2 * S) :
    H = 2 * D - 3 * P := by
  omega

#print axioms mixed_fresh_slot_ranges
#print axioms mixed_fresh_slot_count_from_old_budget
/-- One exact-3 mixed clause with two differently labelled old literals
and its assigned fresh literal. -/
def pairMixedClause {P : Nat} (F : Nat)
    (pairs : Fin P → Nat × Nat) (i : Fin P) : List (Sum Nat Nat) :=
  [Sum.inl (pairs i).1, Sum.inl (pairs i).2, Sum.inr (i.val % F)]

/-- One exact-3 mixed clause with one old literal and its two adjacent
cyclic fresh slots. -/
def singleMixedClause {S : Nat}
    (P F : Nat) (old : Fin S → Nat) (i : Fin S) : List (Sum Nat Nat) :=
  [Sum.inl (old i), Sum.inr ((P + 2 * i.val) % F),
    Sum.inr ((P + 2 * i.val + 1) % F)]

def pairMixedClauseFamily {P : Nat} (F : Nat) (pairs : Fin P → Nat × Nat) :
    List (List (Sum Nat Nat)) :=
  (List.finRange P).map (pairMixedClause F pairs)

def singleMixedClauseFamily {S : Nat} (P F : Nat) (old : Fin S → Nat) :
    List (List (Sum Nat Nat)) :=
  (List.finRange S).map (singleMixedClause P F old)

def mixedClauseFamily {P S : Nat} (F : Nat) (pairs : Fin P → Nat × Nat)
    (old : Fin S → Nat) : List (List (Sum Nat Nat)) :=
  pairMixedClauseFamily F pairs ++ singleMixedClauseFamily P F old

theorem pair_mixed_clause_valid
    {P : Nat} (F : Nat) (pairs : Fin P → Nat × Nat) (i : Fin P)
    (hDifferent : (pairs i).1 ≠ (pairs i).2) :
    (pairMixedClause F pairs i).length = 3 ∧
      (pairMixedClause F pairs i).Nodup := by
  simp [pairMixedClause, hDifferent]

theorem single_mixed_clause_valid
    {S : Nat} (P F : Nat) (old : Fin S → Nat) (i : Fin S)
    (hF : 2 ≤ F) :
    (singleMixedClause P F old i).length = 3 ∧
      (singleMixedClause P F old i).Nodup := by
  have hFresh := consecutive_fresh_stream_slots_distinct F
    (P + 2 * i.val) hF
  simp [singleMixedClause, hFresh]

theorem mixed_clause_family_length
    {P S : Nat} (F : Nat) (pairs : Fin P → Nat × Nat) (old : Fin S → Nat) :
    (mixedClauseFamily F pairs old).length = P + S := by
  simp [mixedClauseFamily, pairMixedClauseFamily, singleMixedClauseFamily]

/-- Each indexed clause in the complete mixed family is a nodup 3-clause
provided paired old variables differ and `F ≥ 2`. -/
theorem mixed_clause_family_valid
    {P S : Nat} (F : Nat) (pairs : Fin P → Nat × Nat) (old : Fin S → Nat)
    (hDifferent : ∀ i, (pairs i).1 ≠ (pairs i).2) (hF : 2 ≤ F)
    (clause : List (Sum Nat Nat))
    (hc : clause ∈ mixedClauseFamily F pairs old) :
    clause.length = 3 ∧ clause.Nodup := by
  simp only [mixedClauseFamily, List.mem_append] at hc
  rcases hc with hp | hs
  · rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    exact pair_mixed_clause_valid F pairs i (hDifferent i)
  · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩
    exact single_mixed_clause_valid P F old i hF

#print axioms pair_mixed_clause_valid
#print axioms single_mixed_clause_valid
#print axioms mixed_clause_family_length
#print axioms mixed_clause_family_valid

def CompleteFreshOnlyBucketStatement (F H L : Nat) : Prop :=
    (cyclicResidualCounts F H).sum = 3 * L ∧
    (∀ v, v < F → 4 - (cyclicMixedStream F H).count v ≤ L) ∧
    (residualFreshOnlyClauseFamily F H L).length = L ∧
    (∀ clause, clause ∈ residualFreshOnlyClauseFamily F H L →
      clause.length = 3 ∧ clause.Nodup)

/-- Fresh-only completion, including L=0, using the public residual bucket
lemmas carried by the standalone model. -/
theorem complete_fresh_only_bucket_all_L
    (F H L : Nat) (hF : 3 ≤ F)
    (hSlots : H + 3 * L = 4 * F) :
    CompleteFreshOnlyBucketStatement F H L := by
  have hsum := cyclic_residual_counts_sum F H L (by omega) (Nat.zero_le _) hSlots
  have hbound : ∀ v, v < F →
      4 - (cyclicMixedStream F H).count v ≤ L := by
    intro v hv
    exact cyclic_residual_count_le_uniform F H L v hF hSlots hv
  have hlength := residual_fresh_only_clause_family_length F H L
  have hclauses : ∀ clause,
      clause ∈ residualFreshOnlyClauseFamily F H L →
      clause.length = 3 ∧ clause.Nodup := by
    intro clause hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    have hb' : b < L := List.mem_range.mp hb
    constructor
    · rfl
    · by_cases hL : 1 ≤ L
      · exact residual_fresh_only_clause_nodup F H L b hF hL hSlots hb'
      · have : False := by omega
        exact this.elim
  exact ⟨hsum, hbound, hlength, hclauses⟩

#print axioms complete_fresh_only_bucket_all_L

/-- The antipodal position schedule gives distinct old-variable pairs in the
non-dominant range (`d ≤ ceil(D/2)`). -/
theorem antipodal_old_stub_pairs_are_distinct
    (deficits : List Nat) (D d P i : Nat)
    (hD : D = deficits.sum)
    (hP : P ≤ D / 2) (hi : i < P)
    (hMax : ∀ n, n ∈ deficits → n ≤ d)
    (hOffset : d ≤ (D + 1) / 2) :
    oldStubOwner deficits i ≠ oldStubOwner deficits (i + (D + 1) / 2) := by
  have hDtwo : 2 ≤ D := by omega
  have hRightBound : i + (D + 1) / 2 < D := by omega
  have hLeftBound : i < D := by omega
  have hBlocks := old_stub_blocks_size_le deficits d hMax
  exact old_stub_owner_separated_positions_distinct deficits d i
    (i + (D + 1) / 2) ((D + 1) / 2) hBlocks (by omega) hOffset
    (by simpa only [hD] using hLeftBound)
    (by simpa only [hD] using hRightBound)



/-- A whole size-`P` antipodal schedule: each pair uses two in-range old
stubs, distinct variables, and no stub is reused by a different pair. -/
theorem antipodal_old_stub_pair_schedule
    (deficits : List Nat) (D d P : Nat)
    (hD : D = deficits.sum) (hP : P ≤ D / 2)
    (hMax : ∀ n, n ∈ deficits → n ≤ d)
    (hOffset : d ≤ (D + 1) / 2) :
    (∀ i, i < P →
      i < D ∧ i + (D + 1) / 2 < D ∧
      oldStubOwner deficits i ≠ oldStubOwner deficits (i + (D + 1) / 2)) ∧
    (∀ i j, i < P → j < P → i ≠ j →
      i ≠ j + (D + 1) / 2 ∧ i + (D + 1) / 2 ≠ j) ∧
    (∀ i j, i < P → j < P →
      ((i, i + (D + 1) / 2) = (j, j + (D + 1) / 2) ↔ i = j)) := by
  have hp : P ≤ (D + 1) / 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hpair := antipodal_old_stub_pairs_are_distinct deficits D d P i
      hD hP hi hMax hOffset
    have hleft : i < D := by omega
    have hright : i + (D + 1) / 2 < D := by omega
    exact ⟨hleft, hright, hpair⟩
  · intro i j hi hj hij
    constructor <;> omega
  · intro i j hi hj
    constructor
    · intro heq
      exact (Prod.mk.inj heq).1
    · intro hEq
      subst j
      rfl

#print axioms antipodal_old_stub_pair_schedule
/-- The numerical cap `min(floor(D/2), D-d)` has the expected balanced and
dominant branches, provided `d` is a deficit among the `D` stubs. -/
theorem old_pair_capacity_cases (D d : Nat) (hd : d ≤ D) :
    (d ≤ (D + 1) / 2 →
      min (D / 2) (D - d) = D / 2) ∧
    ((D + 1) / 2 < d →
      min (D / 2) (D - d) = D - d) := by
  constructor
  · intro hbal
    have hcap : D / 2 ≤ D - d := by omega
    exact Nat.min_eq_left hcap
  · intro hdom
    have hcap : D - d ≤ D / 2 := by omega
    exact Nat.min_eq_right hcap

#print axioms old_pair_capacity_cases
/-- Every `P ≤ M` is realized in the balanced regime by the first `P`
antipodal pairs. -/
theorem balanced_all_P_stub_pairing
    (deficits : List Nat) (D d P : Nat)
    (hD : D = deficits.sum) (hd : d ≤ D)
    (hP : P ≤ min (D / 2) (D - d))
    (hMax : ∀ n, n ∈ deficits → n ≤ d)
    (hBalanced : d ≤ (D + 1) / 2) :
    (∀ i, i < P →
      i < D ∧ i + (D + 1) / 2 < D ∧
      oldStubOwner deficits i ≠ oldStubOwner deficits (i + (D + 1) / 2)) ∧
    (∀ i j, i < P → j < P → i ≠ j →
      i ≠ j + (D + 1) / 2 ∧ i + (D + 1) / 2 ≠ j) ∧
    (∀ i j, i < P → j < P →
      ((i, i + (D + 1) / 2) = (j, j + (D + 1) / 2) ↔ i = j)) := by
  have hCapacity :=
    (old_pair_capacity_cases D d hd).1 hBalanced
  rw [hCapacity] at hP
  exact antipodal_old_stub_pair_schedule deficits D d P hD hP hMax hBalanced

#print axioms balanced_all_P_stub_pairing
/-- If a dominant group is the first block, each non-dominant stub pairs
with a distinct stub in that block. For a dominant profile `E < d`, this
realizes every `P ≤ M = E`. -/
theorem dominant_head_all_P_stub_pairing
    (rest : List Nat) (d P : Nat)
    (hDominant : rest.sum < d) (hP : P ≤ rest.sum)
    (hMax : ∀ n, n ∈ d :: rest → n ≤ d) :
    (∀ i, i < P →
      i < (d :: rest).sum ∧ d + i < (d :: rest).sum ∧
      oldStubOwner (d :: rest) i ≠ oldStubOwner (d :: rest) (d + i)) ∧
    (∀ i j, i < P → j < P → i ≠ j →
      i ≠ d + j ∧ d + i ≠ j) ∧
    (∀ i j, i < P → j < P →
      ((i, d + i) = (j, d + j) ↔ i = j)) := by
  have hBlocks := old_stub_blocks_size_le (d :: rest) d hMax
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hLeft : i < (d :: rest).sum := by simp; omega
    have hRight : d + i < (d :: rest).sum := by simp; omega
    have hDiff := old_stub_owner_separated_positions_distinct
      (d :: rest) d i (d + i) d hBlocks (by omega) (Nat.le_refl _)
      (by simpa using hLeft) (by simpa using hRight)
    exact ⟨hLeft, hRight, hDiff⟩
  · intro i j hi hj hij
    constructor <;> simp at * <;> omega
  · intro i j hi hj
    constructor
    · intro heq
      exact (Prod.mk.inj heq).1
    · intro hEq
      subst j
      rfl

/-- The stated capacity is exactly the non-dominant stub count in this
dominant-head regime. -/
theorem dominant_head_capacity (rest : List Nat) (d : Nat)
    (hDominant : rest.sum < d) :
    min ((d + rest.sum) / 2) (d + rest.sum - d) = rest.sum := by
  have hHalf : rest.sum ≤ (d + rest.sum) / 2 := by omega
  have hmin := Nat.min_eq_right hHalf
  simpa using hmin

#print axioms dominant_head_all_P_stub_pairing
#print axioms dominant_head_capacity
/-- Finite-set form of the dominant construction: if the non-dominant stub
type has cardinality `E ≤ d`, enumerate it into distinct slots of the
dominant variable. -/
theorem finite_dominant_slot_assignment
    {α : Type} [Fintype α] (E d : Nat)
    (hCard : Fintype.card α = E) (hEd : E ≤ d) :
    ∃ f : α → Fin d, Function.Injective f := by
  classical
  let e : α ≃ Fin E := Fintype.equivFinOfCardEq hCard
  let f : α → Fin d := fun x => Fin.castLE hEd (e x)
  refine ⟨f, ?_⟩
  intro x y hxy
  have hval : (e x).val = (e y).val := by
    simpa [f, Fin.castLE] using congrArg Fin.val hxy
  apply e.injective
  exact Fin.ext hval

#print axioms finite_dominant_slot_assignment


/-- General-order dominant construction with original group indices retained.
The cardinal premise is exactly that deleting the dominant group leaves E
stubs. The injection assigns all of them distinct local slots of the
dominant variable. -/
theorem dominant_profile_indexed_matching
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}] (E d : Nat)
    (_hDominant : profile.get a = d)
    (hCard : Fintype.card {s : IndexedOldStub profile // s.1 ≠ a} = E)
    (hEd : E ≤ d) :
    ∃ f : {s : IndexedOldStub profile // s.1 ≠ a} → Fin d,
      Function.Injective f ∧
      (∀ s : {s : IndexedOldStub profile // s.1 ≠ a},
        s.val.1 ≠ a) := by
  obtain ⟨f, hf⟩ := finite_dominant_slot_assignment
    (α := {s : IndexedOldStub profile // s.1 ≠ a}) E d hCard hEd
  exact ⟨f, hf, fun s => s.property⟩

/-- Taking an initial segment of the finite enumeration realizes every
P ≤ E, still using distinct original-index-labelled stubs and dominant
slots. -/
theorem dominant_profile_indexed_matching_all_P
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}] (E d P : Nat)
    (hDominant : profile.get a = d)
    (hCard : Fintype.card {s : IndexedOldStub profile // s.1 ≠ a} = E)
    (hP : P ≤ E) (hEd : E ≤ d) :
    ∃ pair : Fin P → ({s : IndexedOldStub profile // s.1 ≠ a} × Fin d),
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.1 ≠ a) := by
  obtain ⟨f, hf, hOwner⟩ :=
    dominant_profile_indexed_matching profile a E d hDominant hCard hEd
  let e : {s : IndexedOldStub profile // s.1 ≠ a} ≃ Fin E :=
    Fintype.equivFinOfCardEq hCard
  let pair : Fin P → ({s : IndexedOldStub profile // s.1 ≠ a} × Fin d) :=
    fun i => (e.symm (Fin.castLE hP i), f (e.symm (Fin.castLE hP i)))
  refine ⟨pair, ?_, ?_⟩
  · intro i j hij
    have hs : e.symm (Fin.castLE hP i) = e.symm (Fin.castLE hP j) :=
      congrArg Prod.fst hij
    have hfin : Fin.castLE hP i = Fin.castLE hP j :=
      e.symm.injective hs
    apply Fin.ext
    have hval : i.val = j.val := by
      simpa [Fin.castLE] using congrArg Fin.val hfin
    exact hval
  · intro i
    exact hOwner (e.symm (Fin.castLE hP i))



/-- The dominant group's fiber in the indexed old-stub type is its finite
local slot type. -/
noncomputable def dominant_stub_fiber_equiv
    (profile : List Nat) (a : Fin profile.length) :
    {s : IndexedOldStub profile // s.1 = a} ≃ Fin (profile.get a) where
  toFun s := by
    rcases s with ⟨⟨v, k⟩, hv⟩
    cases hv
    exact k
  invFun k := ⟨⟨a, k⟩, rfl⟩
  left_inv s := by
    rcases s with ⟨⟨v, k⟩, hv⟩
    cases hv
    rfl
  right_inv k := by
    rfl

/-- The arbitrary-index non-dominant stub subtype has exactly total stubs
minus the designated dominant deficit. This closes the finite-cardinality
bridge needed by the dominant injection. -/
theorem non_dominant_indexed_stub_card
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}] :
    Fintype.card {s : IndexedOldStub profile // s.1 ≠ a} =
      Fintype.card (IndexedOldStub profile) - profile.get a := by
  classical
  let p : IndexedOldStub profile → Prop := fun s => s.1 = a
  letI : Fintype {s : IndexedOldStub profile // p s} :=
    Fintype.ofEquiv (Fin (profile.get a)) (dominant_stub_fiber_equiv profile a).symm
  have hFiber :
      Fintype.card {s : IndexedOldStub profile // p s} = profile.get a := by
    calc
      _ = Fintype.card (Fin (profile.get a)) :=
        Fintype.card_congr (dominant_stub_fiber_equiv profile a)
      _ = profile.get a := by simp
  have hcomp :=
    Fintype.card_subtype_compl (α := IndexedOldStub profile) p
  rw [hFiber] at hcomp
  simpa [p] using hcomp
/-- Dominant matching for any profile order, provided the dominant deficit
has at least as many stubs as all other variables combined. Labels in the
witness are the original `Fin profile.length` indices. -/
theorem arbitrary_order_dominant_all_P
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}]
    (d P : Nat) (hDominant : profile.get a = d)
    (hDominantCapacity :
      Fintype.card (IndexedOldStub profile) - d ≤ d)
    (hP : P ≤ Fintype.card (IndexedOldStub profile) - d) :
    ∃ pair : Fin P →
        ({s : IndexedOldStub profile // s.1 ≠ a} × Fin d),
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.1 ≠ a) := by
  have hCard :
      Fintype.card {s : IndexedOldStub profile // s.1 ≠ a} =
        Fintype.card (IndexedOldStub profile) - d := by
    rw [non_dominant_indexed_stub_card, hDominant]
  exact dominant_profile_indexed_matching_all_P profile a
    (Fintype.card (IndexedOldStub profile) - d) d P
    hDominant hCard hP hDominantCapacity

#print axioms non_dominant_indexed_stub_card
/-- The indexed finite stub type counts exactly the sum of the profile. -/
theorem indexed_old_stub_card_eq_sum (profile : List Nat) :
    Fintype.card (IndexedOldStub profile) = profile.sum := by
  classical
  simp [IndexedOldStub]

#print axioms indexed_old_stub_card_eq_sum
/-- Any matching of indexed old stubs has at most `D/2` pairs and at most
`D-d` pairs when the designated variable has deficit `d`. -/
theorem any_indexed_stub_matching_card_bound
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}]
    (d P : Nat) (hDominant : profile.get a = d)
    (pair : Fin P → IndexedOldStub profile × IndexedOldStub profile)
    (hDifferent : ∀ i, (pair i).1.1 ≠ (pair i).2.1)
    (hNoReuse : ∀ i j (b c : Bool),
      (if b then (pair i).2 else (pair i).1) =
        (if c then (pair j).2 else (pair j).1) →
      i = j ∧ b = c) :
    P ≤ min (Fintype.card (IndexedOldStub profile) / 2)
      (Fintype.card (IndexedOldStub profile) - d) := by
  classical
  let endpoint : Fin P × Bool → IndexedOldStub profile :=
    fun x => if x.2 = true then (pair x.1).2 else (pair x.1).1
  have hendpoint : Function.Injective endpoint := by
    intro x y hxy
    rcases x with ⟨i, b⟩
    rcases y with ⟨j, c⟩
    have h := hNoReuse i j b c (by simpa [endpoint] using hxy)
    rcases h with ⟨hij, hbc⟩
    subst j
    subst c
    rfl
  have hAllCard := Fintype.card_le_of_injective endpoint hendpoint
  have hTwoP : 2 * P ≤ Fintype.card (IndexedOldStub profile) := by
    simpa [Nat.mul_comm] using hAllCard
  have hHalf : P ≤ Fintype.card (IndexedOldStub profile) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    simpa [Nat.mul_comm] using hTwoP
  let side : Fin P → Bool :=
    fun i => decide ((pair i).1.1 = a)
  let chosen : Fin P → IndexedOldStub profile :=
    fun i =>
      if h : (pair i).1.1 = a then (pair i).2 else (pair i).1
  let other : Fin P → {s : IndexedOldStub profile // s.1 ≠ a} :=
    fun i =>
      ⟨chosen i, by
        by_cases h : (pair i).1.1 = a
        · simp [chosen, h]
          intro hRight
          exact hDifferent i (h.trans hRight.symm)
        · simp [chosen, h]⟩
  have hother : Function.Injective other := by
    intro i j hij
    have hval : chosen i = chosen j := by
      simpa [other] using congrArg Subtype.val hij
    have h := hNoReuse i j (side i) (side j) (by simpa [chosen, side] using hval)
    exact h.1
  have hNonDominantCard :=
    Fintype.card_le_of_injective other hother
  have hNonDominantEq :=
    non_dominant_indexed_stub_card profile a
  rw [hDominant] at hNonDominantEq
  have hOutside :       P ≤ Fintype.card (IndexedOldStub profile) - d := by
    calc
      P ≤ Fintype.card {s : IndexedOldStub profile // s.1 ≠ a} := by
        simpa using hNonDominantCard
      _ = Fintype.card (IndexedOldStub profile) - d := hNonDominantEq
  exact Nat.le_min.mpr ⟨hHalf, hOutside⟩

#print axioms any_indexed_stub_matching_card_bound
/-- The matching upper bound in the profile's original deficit-sum
notation. -/
theorem profile_stub_matching_card_bound
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}]
    (d P : Nat) (hDominant : profile.get a = d)
    (pair : Fin P → IndexedOldStub profile × IndexedOldStub profile)
    (hDifferent : ∀ i, (pair i).1.1 ≠ (pair i).2.1)
    (hNoReuse : ∀ i j (b c : Bool),
      (if b then (pair i).2 else (pair i).1) =
        (if c then (pair j).2 else (pair j).1) →
      i = j ∧ b = c) :
    P ≤ min (profile.sum / 2) (profile.sum - d) := by
  have h := any_indexed_stub_matching_card_bound profile a d P
    hDominant pair hDifferent hNoReuse
  simpa [indexed_old_stub_card_eq_sum profile] using h

#print axioms profile_stub_matching_card_bound
#print axioms arbitrary_order_dominant_all_P

/-- Dominant construction for an arbitrary finite deficit profile. The
witness retains the original group indices; no head-reordering or index
renaming is used. -/
theorem arbitrary_profile_dominant_stub_pairing
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}]
    (d P : Nat) (hDominant : profile.get a = d)
    (hDominantCapacity : profile.sum - d ≤ d)
    (hP : P ≤ profile.sum - d) :
    ∃ pair : Fin P →
        ({s : IndexedOldStub profile // s.1 ≠ a} × Fin d),
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.1 ≠ a) := by
  have hCardTotal := indexed_old_stub_card_eq_sum profile
  have hEd : Fintype.card (IndexedOldStub profile) - d ≤ d := by
    rw [hCardTotal]
    exact hDominantCapacity
  have hPairs : P ≤ Fintype.card (IndexedOldStub profile) - d := by
    rw [hCardTotal]
    exact hP
  exact arbitrary_order_dominant_all_P profile a d P hDominant hEd hPairs
/-- Any member of a natural-number list is bounded by its total sum. -/
theorem nat_mem_le_sum (values : List Nat) (x : Nat) (hx : x ∈ values) :
    x ≤ values.sum := by
  induction values with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [List.sum_cons]
      · have htail := ih hx
        simp only [List.sum_cons]
        omega



/-- Maximum-stub pairing for an arbitrary deficit profile, including a
dominant group at any original index. The two branches use respectively the
balanced positional schedule and the original-index-labelled dominant
injection. -/
theorem max_deficit_stub_pairing_all_P
    (profile : List Nat) (a : Fin profile.length) (P : Nat)
    (hMax : ∀ n, n ∈ profile → n ≤ profile.get a)
    (hP : P ≤ min (profile.sum / 2) (profile.sum - profile.get a)) :
    maxDeficitPairingStatement profile a P := by
  let D := profile.sum
  let d := profile.get a
  have hmem : d ∈ profile := List.get_mem profile a
  have hd : d ≤ D := nat_mem_le_sum profile d hmem
  have hPleft : P ≤ D / 2 := le_trans hP (min_le_left _ _)
  have hPright : P ≤ D - d := le_trans hP (min_le_right _ _)
  by_cases hDominant : D - d ≤ d
  · right
    have hCapHalf : D - d ≤ D / 2 := by omega
    have hCapacity : min (D / 2) (D - d) = D - d :=
      Nat.min_eq_right hCapHalf
    have hP' : P ≤ D - d := by
      simpa [D, d] using hPright
    exact arbitrary_profile_dominant_stub_pairing profile a d P rfl
      (by simpa [D, d] using hDominant) (by simpa [D, d] using hP')
  · left
    have hBalanced : d ≤ (D + 1) / 2 := by omega
    have hCapacity := (old_pair_capacity_cases D d hd).1 hBalanced
    have hP' : P ≤ min (D / 2) (D - d) := by
      rw [hCapacity]
      exact hPleft
    exact balanced_all_P_stub_pairing profile D d P rfl hd hP' hMax hBalanced

#print axioms max_deficit_stub_pairing_all_P
/-- The maximum `M` is attained for every profile, and no old-stub matching
can exceed it. -/
theorem optimal_old_stub_matching
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}]
    (hMax : ∀ n, n ∈ profile → n ≤ profile.get a) :
    maxDeficitPairingStatement profile a
        (min (profile.sum / 2) (profile.sum - profile.get a)) ∧
    (∀ (Q : Nat)
      (pair : Fin Q → IndexedOldStub profile × IndexedOldStub profile),
      (∀ i, (pair i).1.1 ≠ (pair i).2.1) →
      (∀ i j (b c : Bool),
        (if b then (pair i).2 else (pair i).1) =
          (if c then (pair j).2 else (pair j).1) →
        i = j ∧ b = c) →
      Q ≤ min (profile.sum / 2) (profile.sum - profile.get a)) := by
  refine ⟨?_, ?_⟩
  · exact max_deficit_stub_pairing_all_P profile a
      (min (profile.sum / 2) (profile.sum - profile.get a)) hMax le_rfl
  · intro Q pair hDifferent hNoReuse
    exact profile_stub_matching_card_bound profile a (profile.get a) Q rfl
      pair hDifferent hNoReuse

#print axioms optimal_old_stub_matching
/-- Combined count-level result: the optimal-range old-stub pairing
witness, the cyclic mixed-slot allocation, and all fresh-only residual
clauses. This is not a formula-level CNF or IPS theorem. -/
theorem exact_four_slot_construction_bridge
    (profile : List Nat) (a : Fin profile.length)
    (P F H L : Nat)
    (hMax : ∀ n, n ∈ profile → n ≤ profile.get a)
    (hP : P ≤ min (profile.sum / 2) (profile.sum - profile.get a))
    (hF : 3 ≤ F) (hSlots : H + 3 * L = 4 * F)
    (hMixedSlots : H = P + 2 * (profile.sum - 2 * P)) :
    maxDeficitPairingStatement profile a P ∧
    MixedFreshSlotRangeStatement P (profile.sum - 2 * P) F H ∧
    CompleteFreshOnlyBucketStatement F H L := by
  refine ⟨max_deficit_stub_pairing_all_P profile a P hMax hP, ?_, ?_⟩
  · exact mixed_fresh_slot_ranges P (profile.sum - 2 * P) F H
      hMixedSlots (by omega)
  · exact complete_fresh_only_bucket_all_L F H L hF hSlots

#print axioms exact_four_slot_construction_bridge
/-- The optimal old-stub matching contract: every `P ≤ min(D/2, D-d)` is realized in the balanced positional or dominant indexed branch, and every indexed matching obeys the same upper bound. -/
theorem solution
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}]
    (hMax : ∀ n, n ∈ profile → n ≤ profile.get a) :
    maxDeficitPairingStatement profile a
        (min (profile.sum / 2) (profile.sum - profile.get a)) ∧
    (∀ (Q : Nat)
      (pair : Fin Q → IndexedOldStub profile × IndexedOldStub profile),
      (∀ i, (pair i).1.1 ≠ (pair i).2.1) →
      (∀ i j (b c : Bool),
        (if b then (pair i).2 else (pair i).1) =
          (if c then (pair j).2 else (pair j).1) →
        i = j ∧ b = c) →
      Q ≤ min (profile.sum / 2) (profile.sum - profile.get a)) := by
  exact optimal_old_stub_matching profile a hMax

#check _root_.solution
#print axioms _root_.solution




