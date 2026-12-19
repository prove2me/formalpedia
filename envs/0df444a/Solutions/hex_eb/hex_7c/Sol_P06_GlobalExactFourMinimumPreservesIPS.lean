-- Prove2me | solution 1 for P06_GlobalExactFourMinimumPreservesIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T19:52:07.551486+00:00
-- url     : https://prove2.me/submissions/c9419595-ea08-4162-a9d1-dd7795c7220e

import Definitions.hex_54.hex_24.Def_P06_GlobalExactFourModel
import Theorems.hex_94.hex_6e.Thm_P06_UniformIndexedMaximum
import Theorems.hex_28.hex_d7.Thm_P06_LargeFreshSlotOptimum
import Theorems.hex_c1.hex_cb.Thm_P06_InertPaddingPreservesIPSDegree


private theorem perm_range_of_cover (n : Nat) (xs : List Nat)
    (hlen : xs.length = n) (hcover : ∀ p, p < n → p ∈ xs) :
    xs.Perm (List.range n) := by
  have hsub : List.range n ⊆ xs := fun _ hp => hcover _ (List.mem_range.mp hp)
  exact ((List.nodup_range.subperm hsub).perm_of_length_le (by simp [hlen])).symm

theorem bucket_positions_perm_range (L : Nat) :
    ((List.range L).flatMap (bucketPositions L)).Perm (List.range (3 * L)) := by
  apply perm_range_of_cover
  · rw [List.length_flatMap]
    change ((List.range L).map (fun _ => 3)).sum = 3 * L
    rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_comm]
  · intro p hp
    apply List.mem_flatMap.mpr
    by_cases h : p < L
    · exact ⟨p, List.mem_range.mpr h, by simp [bucketPositions]⟩
    by_cases h' : p < 2 * L
    · exact ⟨p - L, List.mem_range.mpr (by omega), by simp [bucketPositions]; omega⟩
    exact ⟨p - 2 * L, List.mem_range.mpr (by omega), by simp [bucketPositions]; omega⟩

private theorem stub_length_from (ds : List Nat) (start base : Nat) :
    ((oldStubBlocksFrom ds start base).flatMap stubsOfBlock).length = ds.sum := by
  induction ds generalizing start base with
  | nil => rfl
  | cons d ds ih =>
    rw [oldStubBlocksFrom, List.flatMap_cons, List.length_append, ih]
    simp [stubsOfBlock]

private theorem old_stub_owner_mem (ds : List Nat) (p : Nat) (hp : p < ds.sum) :
    (oldStubOwner ds p, p) ∈ oldStubsByBlock ds := by
  obtain ⟨⟨⟨v, k⟩, b⟩, hb, hvar, howner, hsize, hpos⟩ :=
    P06ExactFourCompletion.old_stub_position_witness_exists ds p hp
  apply List.mem_flatMap.mpr
  refine ⟨b, hb, List.mem_map.mpr ⟨k.val, List.mem_range.mpr ?_, ?_⟩⟩
  · exact (show k.val < ds.get v from k.isLt).trans_eq hsize
  · exact Prod.ext (hvar.trans howner) hpos.symm

theorem old_stub_positions_perm_range (ds : List Nat) :
    ((oldStubsByBlock ds).map Prod.snd).Perm (List.range ds.sum) := by
  apply perm_range_of_cover
  · rw [List.length_map]
    exact stub_length_from ds 0 0
  · intro p hp
    exact List.mem_map.mpr ⟨(_, p), old_stub_owner_mem ds p hp, rfl⟩

theorem old_stub_owners_perm (ds : List Nat) :
    ((List.range ds.sum).map (oldStubOwner ds)).Perm ((oldStubsByBlock ds).map Prod.fst) := by
  have hpos := old_stub_positions_perm_range ds
  apply (hpos.symm.map (oldStubOwner ds)).trans
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  rintro ⟨v, p⟩ h
  have hp : p < ds.sum := List.mem_range.mp (hpos.mem_iff.mp (List.mem_map.mpr ⟨(v, p), h, rfl⟩))
  exact congrArg Prod.fst (List.inj_on_of_nodup_map (hpos.symm.nodup List.nodup_range)
    (old_stub_owner_mem ds p hp) h rfl)

private theorem stub_var_ge (ds : List Nat) (start base : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom ds start base) :
    base ≤ b.varId := by
  induction ds generalizing start base with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
    rw [oldStubBlocksFrom, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih _ _ hb)

private theorem stub_block_count_from (ds : List Nat) (start base i : Nat)
    (hi : i < ds.length) :
    (((oldStubBlocksFrom ds start base).flatMap stubsOfBlock).map Prod.fst).count
      (base + i) = ds[i] := by
  induction ds generalizing start base i with
  | nil => simp at hi
  | cons d ds ih =>
    have head : (stubsOfBlock ⟨base, start, d⟩).map Prod.fst = List.replicate d base := by
      simp only [stubsOfBlock, List.map_map, Function.comp_def, List.map_const', List.length_range]
    rw [oldStubBlocksFrom, List.flatMap_cons, List.map_append, head, List.count_append]
    cases i with
    | zero =>
      have absent : base ∉ ((oldStubBlocksFrom ds (start + d) (base + 1)).flatMap
          stubsOfBlock).map Prod.fst := by
        intro h
        obtain ⟨⟨v, p⟩, hm, rfl⟩ := List.mem_map.mp h
        obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp hm
        have hge := stub_var_ge ds (start + d) (v + 1) b hb
        obtain ⟨k, _, he⟩ := List.mem_map.mp hs
        have he : b.varId = v := congrArg Prod.fst he
        omega
      simp [List.count_eq_zero_of_not_mem absent]
    | succ i =>
      rw [List.count_replicate, if_neg (by simp), Nat.zero_add,
        show base + i.succ = base + 1 + i by omega]
      exact ih (start + d) (base + 1) i (by simpa using hi)

theorem old_stub_owner_count (ds : List Nat) (v : Nat) (hv : v < ds.length) :
    ((List.range ds.sum).map (oldStubOwner ds)).count v = ds[v] := by
  rw [(old_stub_owners_perm ds).count_eq]
  simpa only [oldStubsByBlock, oldStubBlocks, Nat.zero_add] using stub_block_count_from ds 0 0 v hv

private theorem count_inr_map (xs : List Nat) (v : Nat) :
    (xs.map (Sum.inr (α := Nat))).count (Sum.inr v) = xs.count v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    rfl

private theorem mod_cycle (F q r : Nat) (hr : r ≤ F) :
    ((List.range r).map (fun i => (F * q + i) % F)) = List.range r := by
  refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
  intro i hi
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hr)]
  rfl

private theorem full_cycles (F q : Nat) :
    (List.range (F * q)).map (· % F) =
      (List.range q).flatMap (fun _ => List.range F) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, ih, List.range_succ (n := q),
      List.flatMap_append, List.flatMap_singleton, List.map_map]
    exact congrArg (_ ++ ·) (mod_cycle F q F (Nat.le_refl _))

theorem range_mod_eq_cyclic_stream (F H : Nat) (hF : 0 < F) :
    (List.range H).map (· % F) = cyclicMixedStream F H := by
  conv => lhs; arg 2; arg 1; rw [← Nat.div_add_mod H F]
  rw [List.range_add, List.map_append, full_cycles, List.map_map]
  exact congrArg (_ ++ ·) (mod_cycle F (H / F) (H % F) (Nat.mod_lt H hF).le)

private def remainingSlots (F H L : Nat) := (List.range (3 * L)).map (fun i => (H + i) % F)

private theorem cycle_partition_count (F H L v : Nat) (hF : 0 < F)
    (hSlots : H + 3 * L = 4 * F) (hv : v < F) :
    (cyclicMixedStream F H).count v + (remainingSlots F H L).count v = 4 := by
  have h := full_cycles F 4
  rw [Nat.mul_comm F 4, ← hSlots, List.range_add, List.map_append,
    range_mod_eq_cyclic_stream F H hF, List.map_map] at h
  rw [← List.count_append]
  change ((cyclicMixedStream F H) ++ (List.range (3 * L)).map ((· % F) ∘ (H + ·))).count v = _
  rw [h, List.count_flatMap]
  simp [Function.comp_def, List.count_range, hv, List.map_const']

private theorem cyclic_residual_counts_sum (F H L : Nat) (hF : 0 < F)
    (hSlots : H + 3 * L = 4 * F) :
    (cyclicResidualCounts F H).sum = 3 * L := by
  let xs := remainingSlots F H L
  have eq : cyclicResidualCounts F H = (List.range F).map (fun i => xs.count i) := by
    apply List.map_congr_left
    intro i hi
    have h := cycle_partition_count F H L i hF hSlots (List.mem_range.mp hi)
    exact Nat.sub_eq_of_eq_add (h.symm.trans (Nat.add_comm _ _))
  have sub : xs.toFinset ⊆ (List.range F).toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_range.mpr (Nat.mod_lt _ hF))
  rw [eq, ← List.sum_toFinset _ List.nodup_range, ← Finset.sum_subset sub,
    List.sum_toFinset_count_eq_length]
  · simp [xs, remainingSlots]
  · intro i _ hi
    exact List.count_eq_zero_of_not_mem (by simpa using hi)

theorem residual_fresh_only_clause_family_count (F H L v : Nat)
    (hF : 3 ≤ F) (hSlots : H + 3 * L = 4 * F) (hv : v < F) :
    (residualFreshOnlyClauseFamily F H L).flatten.count (Sum.inr v) =
      4 - (cyclicMixedStream F H).count v := by
  let ds := cyclicResidualCounts F H
  have hsum : ds.sum = 3 * L := cyclic_residual_counts_sum F H L (by omega) hSlots
  have hlen : v < ds.length := by simpa [ds, cyclicResidualCounts] using hv
  have hperm := (bucket_positions_perm_range L).map (oldStubOwner ds)
  rw [← hsum] at hperm
  have hfam : (residualFreshOnlyClauseFamily F H L).flatten =
      (((List.range L).flatMap (bucketPositions L)).map (oldStubOwner ds)).map (Sum.inr (α := Nat)) := by
    rw [List.map_flatMap, List.map_flatMap]
    rfl
  rw [hfam, count_inr_map, hperm.count_eq, old_stub_owner_count ds v hlen]
  simp [ds, cyclicResidualCounts]


namespace P06ExactFourCompletion

-- The same projection as in Model, applied to the public, find?-based construction.
def freshPart : List (Sum Nat Nat) → List Nat
  | [] => []
  | Sum.inl _ :: rest => freshPart rest
  | Sum.inr v :: rest => v :: freshPart rest

def freshOccurrenceStream (clauses : List (List (Sum Nat Nat))) : List Nat :=
  clauses.flatMap freshPart

theorem flatten_fresh_count_eq_projected_count
    (clauses : List (List (Sum Nat Nat))) (v : Nat) :
    clauses.flatten.count (Sum.inr v) = (freshOccurrenceStream clauses).count v := by
  rw [List.count_flatten, freshOccurrenceStream, List.count_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  clear hc
  change c.count (Sum.inr v) = (freshPart c).count v
  induction c with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl a =>
      have h : ((Sum.inl a : Sum Nat Nat) == Sum.inr v) = false := rfl
      simp [freshPart, List.count_cons, h, ih]
    | inr a =>
      simp only [freshPart, List.count_cons, ih]
      rfl

private theorem zipIdx_slots {α : Type} (xs : List α) (f : Nat → List Nat) :
    (xs.zipIdx.flatMap (fun x => f x.2)) = (List.range xs.length).flatMap f := by
  rw [← List.flatMap_map Prod.snd f, List.zipIdx_map_snd, List.range_eq_range']

private theorem double_slots (P n : Nat) :
    (List.range n).flatMap (fun j => [P + 2 * j, P + 2 * j + 1]) =
      (List.range (2 * n)).map (P + ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton,
      Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    simp [List.range_succ, Nat.add_assoc]

theorem positional_mixed_fresh_stream (profile : List Nat) (F P H : Nat)
    (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum))
    (hF : 0 < F) (hP : P = pairs.length) (hH : H = P + 2 * singletons.length) :
    freshOccurrenceStream (positionalMixedFamily profile F P pairs singletons) =
      cyclicMixedStream F H := by
  rw [← range_mod_eq_cyclic_stream F H hF, hH, List.range_add, List.map_append]
  unfold freshOccurrenceStream positionalMixedFamily positionalMixedPairFamily
    positionalMixedSingletonFamily
  rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
  congr 1
  · rw [← List.flatMap_singleton' ((List.range P).map (· % F)), List.flatMap_map, hP]
    exact zipIdx_slots pairs (fun i => [i % F])
  · rw [← double_slots, List.map_flatMap]
    exact zipIdx_slots singletons (fun j => [(P + 2 * j) % F, (P + 2 * j + 1) % F])

theorem complete_formula_fresh_degree_four (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum))
    (hThree : 3 ≤ F) (hP : P = pairs.length) (hH : H = P + 2 * singletons.length)
    (hSlots : H + 3 * L = 4 * F) (v : Nat) (hv : v < F) :
    (completeFormula profile F P H L hF pairs singletons).flatten.count (Sum.inr v) = 4 := by
  rw [completeFormula, indexedMixedFamily_forget, List.flatten_append, List.count_append,
    residual_fresh_only_clause_family_count F H L v hThree hSlots hv,
    flatten_fresh_count_eq_projected_count,
    positional_mixed_fresh_stream profile F P H pairs singletons hF hP hH]
  have h := cycle_partition_count F H L v hF hSlots hv
  omega

theorem complete_formula_old_projection (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum)) :
    (completeFormula profile F P H L hF pairs singletons).flatten.filterMap Sum.getLeft? =
      (usedOldStubPositions pairs singletons).map (oldStubOwner profile) := by
  rw [completeFormula, indexedMixedFamily_forget, positionalMixedFamily,
    List.flatten_append, List.filterMap_append]
  have hpure : (residualFreshOnlyClauseFamily F H L).flatten.filterMap Sum.getLeft? = [] := by
    rw [List.flatten_eq_flatMap, List.filterMap_flatMap, List.flatMap_eq_nil_iff]
    intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    rfl
  rw [hpure, List.append_nil, List.flatten_append, List.filterMap_append,
    usedOldStubPositions, List.map_append, List.map_flatMap, List.map_map]
  congr 1
  · rw [positionalMixedPairFamily, List.flatten_eq_flatMap, List.flatMap_map,
      List.filterMap_flatMap]
    conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 pairs]
    rw [List.flatMap_map]
    rfl
  · rw [positionalMixedSingletonFamily, List.flatten_eq_flatMap, List.flatMap_map,
      List.filterMap_flatMap]
    conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 singletons]
    rw [List.map_map, ← List.flatMap_singleton' (singletons.zipIdx.map _), List.flatMap_map]
    rfl

private theorem old_projection_count (xs : List (Sum Nat Nat)) (v : Nat) :
    xs.count (Sum.inl v) = (xs.filterMap Sum.getLeft?).count v := by
  rw [List.count_filterMap, List.count_eq_countP]
  apply congrArg (fun p => xs.countP p)
  funext x
  cases x <;> rfl

theorem complete_formula_old_count (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum))
    (hcover : (usedOldStubPositions pairs singletons).Perm (List.range profile.sum))
    (v : Nat) :
    (completeFormula profile F P H L hF pairs singletons).flatten.count (Sum.inl v) =
      profile[v]?.getD 0 := by
  rw [old_projection_count, complete_formula_old_projection,
    (hcover.map (oldStubOwner profile)).count_eq]
  by_cases hv : v < profile.length
  · rw [old_stub_owner_count profile v hv, List.getElem?_eq_getElem hv]
    rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hv)]
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨x, _, _, he, _, _⟩ := old_stub_position_witness_exists profile p (List.mem_range.mp hp)
    exact hv (he ▸ x.1.1.isLt)

private theorem residual_le_bucket_count (F H L : Nat) (hF : 3 ≤ F)
    (hSlots : H + 3 * L = 4 * F) (v : Nat) (hv : v < F) :
    4 - (cyclicMixedStream F H).count v ≤ L := by
  have hprefix : F * (4 - L) ≤ H := by
    rw [Nat.mul_sub]
    have h := Nat.mul_le_mul_right L hF
    omega
  have hc : ((List.range (F * (4 - L))).map (· % F)).count v = 4 - L := by
    rw [full_cycles, List.count_flatMap]
    simp [Function.comp_def, List.count_range, hv, List.map_const']
  rw [← range_mod_eq_cyclic_stream F H (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hprefix
  rw [List.range_add, List.map_append, List.count_append, hc]
  omega

private theorem block_var_unique (ds : List Nat) (b c : OldStubBlock)
    (hb : b ∈ oldStubBlocks ds) (hc : c ∈ oldStubBlocks ds) (he : b.varId = c.varId) :
    b = c := by
  have ids : (oldStubBlocks ds).map OldStubBlock.varId = List.range ds.length := by
    have h := congrArg (List.map Prod.fst) (old_stub_blocks_profile_from ds 0 0)
    rw [List.map_map, List.map_map] at h
    change (oldStubBlocks ds).map OldStubBlock.varId = ds.zipIdx.map Prod.snd at h
    rw [h, List.zipIdx_map_snd, List.range_eq_range']
  have hd : ((oldStubBlocks ds).map OldStubBlock.varId).Nodup := by
    rw [ids]
    exact List.nodup_range
  exact List.inj_on_of_nodup_map hd hb hc he

private theorem separated_owners (ds : List Nat) (L p q : Nat)
    (hmax : ∀ d ∈ ds, d ≤ L) (hp : p < ds.sum) (hq : q < ds.sum)
    (hsep : p + L ≤ q) : oldStubOwner ds p ≠ oldStubOwner ds q := by
  intro he
  obtain ⟨⟨⟨i, k⟩, b⟩, hb, hbi, hip, _, hpos⟩ := old_stub_position_witness_exists ds p hp
  obtain ⟨⟨⟨j, l⟩, c⟩, hc, hcj, hjq, hsize, hqpos⟩ := old_stub_position_witness_exists ds q hq
  have hbc := block_var_unique ds b c hb hc
    ((hbi.trans hip).trans (he.trans (hcj.trans hjq).symm))
  subst c
  have hlt : l.val < L := Nat.lt_of_lt_of_le l.isLt (hmax _ (List.get_mem ds j))
  change p = b.start + k.val at hpos
  change q = b.start + l.val at hqpos
  omega

/-- Standalone proof of the public residual-bucket interface, without test dependencies. -/
theorem ledger_residual_padding : residualPaddingStatement := by
  intro F H L hF _ hSlots
  have hsum := cyclic_residual_counts_sum F H L (by omega) hSlots
  have hbound := residual_le_bucket_count F H L hF hSlots
  refine ⟨hsum, hbound, by simp [residualFreshOnlyClauseFamily], ?_⟩
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  have hb' := List.mem_range.mp hb
  have hmax : ∀ d ∈ cyclicResidualCounts F H, d ≤ L := by
    intro d hd
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
    exact hbound v (List.mem_range.mp hv)
  have h01 := separated_owners _ L b (b + L) hmax (by omega) (by omega) (by omega)
  have h02 := separated_owners _ L b (b + 2 * L) hmax (by omega) (by omega) (by omega)
  have h12 := separated_owners _ L (b + L) (b + 2 * L) hmax (by omega) (by omega) (by omega)
  simp [h01, h02, h12]

private theorem next_mod_ne (F i : Nat) (hF : 3 ≤ F) : i % F ≠ (i + 1) % F := by
  rw [← Nat.mod_add_mod]
  have hlt := Nat.mod_lt i (by omega : 0 < F)
  by_cases h : i % F + 1 < F
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show i % F + 1 = F by omega, Nat.mod_self]
    omega

theorem complete_formula_clause_valid (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum))
    (hThree : 3 ≤ F) (hSlots : H + 3 * L = 4 * F)
    (hdist : ∀ pair ∈ pairs, oldStubOwner profile pair.1.val ≠ oldStubOwner profile pair.2.val)
    (c : List (Sum Nat Nat)) (hc : c ∈ completeFormula profile F P H L hF pairs singletons) :
    c.length = 3 ∧ c.Nodup := by
  rw [completeFormula, indexedMixedFamily_forget, positionalMixedFamily,
    List.mem_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨⟨pair, i⟩, hi, rfl⟩ := List.mem_map.mp hc
    have h := hdist pair (List.fst_mem_of_mem_zipIdx hi)
    simp [h]
  · obtain ⟨⟨p, j⟩, hj, rfl⟩ := List.mem_map.mp hc
    simp [next_mod_ne F (P + 2 * j) hThree]
  · have hL : 1 ≤ L := by
      obtain ⟨b, hb, _⟩ := List.mem_map.mp hc
      exact Nat.le_trans (Nat.succ_pos b) (List.mem_range.mp hb)
    exact (ledger_residual_padding F H L hThree hL hSlots).2.2.2 c hc

theorem complete_formula_certificate (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum))
    (hThree : 3 ≤ F) (hP : P = pairs.length) (hH : H = P + 2 * singletons.length)
    (hSlots : H + 3 * L = 4 * F)
    (hcover : (usedOldStubPositions pairs singletons).Perm (List.range profile.sum))
    (hdist : ∀ pair ∈ pairs, oldStubOwner profile pair.1.val ≠ oldStubOwner profile pair.2.val) :
    let formula := completeFormula profile F P H L hF pairs singletons
    (∀ v, formula.flatten.count (Sum.inl v) = profile[v]?.getD 0) ∧
    (∀ v < F, formula.flatten.count (Sum.inr v) = 4) ∧
    (∀ c ∈ formula, c.length = 3 ∧ c.Nodup) :=
  ⟨complete_formula_old_count profile F P H L hF pairs singletons hcover,
   complete_formula_fresh_degree_four profile F P H L hF pairs singletons hThree hP hH hSlots,
   complete_formula_clause_valid profile F P H L hF pairs singletons hThree hSlots hdist⟩


end P06ExactFourCompletion


namespace P06ExactFourCompletion

private theorem unused_positions {D : Nat} (taken : List (Fin D)) (hn : taken.Nodup) :
    ∃ rest : List (Fin D), (taken ++ rest).Perm (List.finRange D) := by
  let used := fun i => decide (i ∈ taken)
  have h : taken.Perm ((List.finRange D).filter used) := by
    apply (List.perm_ext_iff_of_nodup hn ((List.nodup_finRange D).filter used)).2
    intro i
    simp [used, List.mem_finRange]
  exact ⟨_, (h.append_right _).trans (List.filter_append_perm used (List.finRange D))⟩

private theorem val_finRange (D : Nat) : (List.finRange D).map Fin.val = List.range D := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

/-- Pull the two sides of a matching back through the public position bijection.
Only positions outside this image are enumerated as singletons. -/
theorem indexed_matching_position_schedule (profile : List Nat) (P : Nat)
    (pair : Fin P → IndexedOldStub profile × IndexedOldStub profile)
    (hm : IndexedOldStubMatching pair) :
    ∃ (pairs : List (PositionPair profile)) (singles : List (Fin profile.sum)),
      pairs.length = P ∧ profile.sum = 2 * P + singles.length ∧
      (usedOldStubPositions pairs singles).Perm (List.range profile.sum) ∧
      ∀ p ∈ pairs, oldStubOwner profile p.1.val ≠ oldStubOwner profile p.2.val := by
  let e := Equiv.ofBijective (indexedOldStubAt profile) (indexedOldStubAt_bijective profile)
  let pos := fun i b => e.symm (indexedPairEndpoint pair i b)
  have inj : ∀ i j b c, pos i b = pos j c → i = j ∧ b = c := by
    intro i j b c he
    exact hm.2 i j b c (e.symm.injective he)
  let mk : Fin P → PositionPair profile := fun i => (pos i false, pos i true)
  let pairs := (List.finRange P).map mk
  let taken := pairs.flatMap (fun p => [p.1, p.2])
  have hn : taken.Nodup := by
    unfold taken pairs
    rw [List.flatMap_map, List.nodup_flatMap]
    constructor
    · intro i _
      have h : pos i false ≠ pos i true := fun he => Bool.false_ne_true (inj i i _ _ he).2
      simp [mk, h]
    · apply (List.nodup_finRange P).imp
      intro i j hij
      apply List.disjoint_left.mpr
      intro x hx hy
      simp only [mk, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact hij (inj i j _ _ h).1
  obtain ⟨singles, hfull⟩ := unused_positions taken hn
  have hp : pairs.length = P := by simp [pairs]
  refine ⟨pairs, singles, hp, ?_, ?_, ?_⟩
  · have ht : taken.length = 2 * P := by
      rw [show taken = pairs.flatMap (fun p => [p.1, p.2]) from rfl, List.length_flatMap]
      change (pairs.map (fun _ => 2)).sum = _
      rw [List.map_const', List.sum_replicate, smul_eq_mul, hp, Nat.mul_comm]
    have hlen := hfull.length_eq
    rw [List.length_append, ht, List.length_finRange] at hlen
    exact hlen.symm
  · have h := hfull.map Fin.val
    rw [val_finRange, List.map_append, show taken = pairs.flatMap (fun p => [p.1, p.2]) from rfl,
      List.map_flatMap] at h
    exact h
  · intro p hp'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp'
    have owner (s : IndexedOldStub profile) : oldStubOwner profile (e.symm s).val = s.1.val := by
      rw [← indexedOldStubAt_owner]
      exact congrArg (fun t : IndexedOldStub profile => t.1.val) (e.apply_symm_apply s)
    change oldStubOwner profile (e.symm (pair i).1).val ≠ oldStubOwner profile (e.symm (pair i).2).val
    rw [owner, owner]
    exact fun he => hm.1 i (Fin.ext he)

/-- Restrict the published maximum matching to exactly the requested pair indices. -/
theorem position_schedule_of_le_maximum (profile : List Nat) (a : Fin profile.length)
    (hMax : ∀ i, profile.get i ≤ profile.get a) (P : Nat)
    (hP : P ≤ min (profile.sum / 2) (profile.sum - profile.get a)) :
    ∃ (pairs : List (PositionPair profile)) (singles : List (Fin profile.sum)),
      pairs.length = P ∧ profile.sum = 2 * P + singles.length ∧
      (usedOldStubPositions pairs singles).Perm (List.range profile.sum) ∧
      ∀ p ∈ pairs, oldStubOwner profile p.1.val ≠ oldStubOwner profile p.2.val := by
  obtain ⟨pair, _, hm, _⟩ := P06_UniformIndexedMaximum profile a hMax
  apply indexed_matching_position_schedule profile P (fun i => pair (i.castLE hP))
  refine ⟨fun i => hm.1 (i.castLE hP), ?_⟩
  intro i j b c he
  obtain ⟨hij, hbc⟩ := hm.2 (i.castLE hP) (j.castLE hP) b c he
  exact ⟨Fin.castLE_injective hP hij, hbc⟩

theorem complete_formula_fresh_outside (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singles : List (Fin profile.sum))
    (hThree : 3 ≤ F) (hP : P = pairs.length) (hH : H = P + 2 * singles.length)
    (hSlots : H + 3 * L = 4 * F) (v : Nat) (hv : F ≤ v) :
    (completeFormula profile F P H L hF pairs singles).flatten.count (Sum.inr v) = 0 := by
  rw [completeFormula, indexedMixedFamily_forget, List.flatten_append, List.count_append,
    flatten_fresh_count_eq_projected_count, positional_mixed_fresh_stream profile F P H
      pairs singles hF hP hH, ← range_mod_eq_cyclic_stream F H hF]
  have hmix : v ∉ (List.range H).map (· % F) := by
    intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact Nat.not_le_of_lt (Nat.mod_lt i hF) hv
  rw [List.count_eq_zero_of_not_mem hmix, Nat.zero_add,
    flatten_fresh_count_eq_projected_count, freshOccurrenceStream]
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨c, hc, hmem⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  have hb' := List.mem_range.mp hb
  have hsum := (ledger_residual_padding F H L hThree (by omega) hSlots).1
  have hne (p : Nat) (hp : p < 3 * L) : oldStubOwner (cyclicResidualCounts F H) p ≠ v := by
    obtain ⟨x, _, _, he, _, _⟩ := old_stub_position_witness_exists (cyclicResidualCounts F H) p
      (by omega)
    have hlt : x.1.1.val < F := by simpa [cyclicResidualCounts] using x.1.1.isLt
    rw [← he]
    omega
  simp only [freshPart, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with he | he | he <;> exact hne _ (by omega) he.symm

theorem complete_formula_fresh_covered (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singles : List (Fin profile.sum))
    (hThree : 3 ≤ F) (hSlots : H + 3 * L = 4 * F) :
    ∀ c ∈ completeFormula profile F P H L hF pairs singles, ∃ v < F, Sum.inr v ∈ c := by
  intro c hc
  rw [completeFormula, indexedMixedFamily_forget, positionalMixedFamily,
    List.mem_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨⟨pair, i⟩, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨i % F, Nat.mod_lt i hF, by simp⟩
  · obtain ⟨⟨p, j⟩, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨(P + 2 * j) % F, Nat.mod_lt _ hF, by simp⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have hb' := List.mem_range.mp hb
    have hsum := (ledger_residual_padding F H L hThree (by omega) hSlots).1
    obtain ⟨x, _, _, he, _, _⟩ := old_stub_position_witness_exists (cyclicResidualCounts F H) b
      (by omega)
    have hlt : x.1.1.val < F := by simpa [cyclicResidualCounts] using x.1.1.isLt
    exact ⟨oldStubOwner (cyclicResidualCounts F H) b, he ▸ hlt, by simp⟩

/-- Setting the fresh variables to true preserves every old value and satisfies the
added positive clauses; the old assignment itself is arbitrary. -/
theorem complete_formula_extends_all (profile : List Nat) (F P H L : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) (singles : List (Fin profile.sum))
    (hThree : 3 ≤ F) (hSlots : H + 3 * L = 4 * F) (old : Nat → Bool) :
    let val : Sum Nat Nat → Bool := Sum.elim old (fun _ => true)
    (∀ i, val (.inl i) = old i) ∧
    ∀ c ∈ completeFormula profile F P H L hF pairs singles, ∃ x ∈ c, val x = true := by
  refine ⟨fun _ => rfl, ?_⟩
  intro c hc
  obtain ⟨v, _, hv⟩ :=
    complete_formula_fresh_covered profile F P H L hF pairs singles hThree hSlots c hc
  exact ⟨.inr v, hv, rfl⟩

/-- A realized schedule records the actual formula and all its degree and width checks. -/
def RealizedLargeFresh (profile : List Nat) (M F : Nat) : Prop :=
  ∃ (P H L : Nat) (hF : 0 < F) (pairs : List (PositionPair profile))
      (singles : List (Fin profile.sum)),
    let formula := completeFormula profile F P H L hF pairs singles
    3 ≤ F ∧ P ≤ M ∧ pairs.length = P ∧ H = P + 2 * singles.length ∧ H + 3 * L = 4 * F ∧
    (usedOldStubPositions pairs singles).Perm (List.range profile.sum) ∧
    (∀ p ∈ pairs, oldStubOwner profile p.1.val ≠ oldStubOwner profile p.2.val) ∧
    (∀ v, formula.flatten.count (Sum.inl v) = profile[v]?.getD 0) ∧
    (∀ v, formula.flatten.count (Sum.inr v) = if v < F then 4 else 0) ∧
    (∀ c ∈ formula, c.length = 3 ∧ c.Nodup)

theorem RealizedLargeFresh.formula_extension {profile : List Nat} {M F : Nat}
    (hr : RealizedLargeFresh profile M F) :
    ∃ (P H L : Nat) (hF : 0 < F) (pairs : List (PositionPair profile))
      (singles : List (Fin profile.sum)),
      let formula := completeFormula profile F P H L hF pairs singles
      P ≤ M ∧ pairs.length = P ∧
      (∀ v, formula.flatten.count (Sum.inl v) = profile[v]?.getD 0) ∧
      (∀ v, formula.flatten.count (Sum.inr v) = if v < F then 4 else 0) ∧
      (∀ c ∈ formula, c.length = 3 ∧ c.Nodup) ∧
      (∀ c ∈ formula, ∃ v < F, Sum.inr v ∈ c) ∧
      (∀ old : Nat → Bool, let val : Sum Nat Nat → Bool := Sum.elim old (fun _ => true)
        (∀ i, val (.inl i) = old i) ∧ ∀ c ∈ formula, ∃ x ∈ c, val x = true) := by
  obtain ⟨P, H, L, hF, pairs, singles, hThree, hP, hp, _, hSlots, _, _, ho, hf, hc⟩ := hr
  exact ⟨P, H, L, hF, pairs, singles, hP, hp, ho, hf, hc,
    complete_formula_fresh_covered profile F P H L hF pairs singles hThree hSlots,
    complete_formula_extends_all profile F P H L hF pairs singles hThree hSlots⟩

theorem realized_large_fresh_iff_schedule (profile : List Nat) (a : Fin profile.length)
    (hMax : ∀ i, profile.get i ≤ profile.get a) (F : Nat) :
    let M := min (profile.sum / 2) (profile.sum - profile.get a)
    RealizedLargeFresh profile M F ↔ LargeFreshSchedule profile.sum M F := by
  constructor
  · rintro ⟨P, H, L, _, pairs, singles, hThree, hP, hp, hH, hslots, hperm, _⟩
    have hlen := hperm.length_eq
    rw [usedOldStubPositions, List.length_append, List.length_flatMap,
      List.length_map, List.length_range] at hlen
    change (pairs.map (fun _ => 2)).sum + singles.length = _ at hlen
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hp] at hlen
    exact ⟨hThree, P, singles.length, L, hP, by omega, by omega⟩
  · rintro ⟨hThree, P, S, L, hP, hD, hslots⟩
    obtain ⟨pairs, singles, hp, htotal, hcover, hdist⟩ :=
      position_schedule_of_le_maximum profile a hMax P hP
    let H := P + 2 * singles.length
    have hF : 0 < F := by omega
    have hSlots : H + 3 * L = 4 * F := by unfold H; omega
    obtain ⟨ho, hf, hc⟩ := complete_formula_certificate profile F P H L hF pairs singles
      hThree hp.symm rfl hSlots hcover hdist
    refine ⟨P, H, L, hF, pairs, singles, hThree, hP, hp, rfl, hSlots, hcover, hdist,
      ho, ?_, hc⟩
    intro v
    split
    · exact hf v (by assumption)
    · exact complete_formula_fresh_outside profile F P H L hF pairs singles hThree hp.symm rfl
        hSlots v (by omega)

theorem large_fresh_formula_optimum (profile : List Nat) (a : Fin profile.length)
    (hMax : ∀ i, profile.get i ≤ profile.get a) :
    let D := profile.sum
    let M := min (D / 2) (D - profile.get a)
    (∀ F, RealizedLargeFresh profile M F ↔
      3 ≤ F ∧ 2 * D - 3 * M ≤ 4 * F ∧ F % 3 = (2 * D) % 3) ∧
    RealizedLargeFresh profile M (LargeFreshMinimum D M) ∧
    (∀ F, RealizedLargeFresh profile M F → LargeFreshMinimum D M ≤ F) := by
  intro D M
  have hreal := realized_large_fresh_iff_schedule profile a hMax
  obtain ⟨_, hiff, hmin, hleast⟩ := P06_LargeFreshSlotOptimum profile a hMax
  exact ⟨fun F => (hreal F).trans (hiff F),
    (hreal _).2 hmin, fun F h => hleast F ((hreal F).1 h)⟩


end P06ExactFourCompletion


namespace SmallFresh

def endpoints (pairs : List (Nat × Nat)) : List Nat :=
  pairs.flatMap fun p => [p.1, p.2]

def Different (pairs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ pairs, p.1 ≠ p.2

def pairBlock (pairs : List (Nat × Nat)) (j : Nat) : Family :=
  pairs.map fun p => [.inl p.1, .inl p.2, .inr j]

def singleBlock (singles : List Nat) : Family :=
  singles.map fun x => [.inl x, .inr 0, .inr 1]

def one (pairs : List (Nat × Nat)) : Family := pairBlock pairs 0

def two (pairs : List (Nat × Nat)) (singles : List Nat) : Family :=
  let k := pairs.length / 2
  pairBlock (pairs.take k) 0 ++ pairBlock (pairs.drop k) 1 ++ singleBlock singles

def Correct (n : Nat) (pairs : List (Nat × Nat)) (singles : List Nat)
    (cs : Family) : Prop :=
  cs.length = pairs.length + singles.length ∧
  (∀ c ∈ cs, c.length = 3 ∧ c.Nodup) ∧
  (∀ j, cs.flatten.count (.inr j) = if j < n then 4 else 0) ∧
  (∀ x, cs.flatten.count (.inl x) = (endpoints pairs ++ singles).count x)

private theorem pair_valid {pairs : List (Nat × Nat)} (hd : Different pairs)
    (j : Nat) {c : List (Sum Nat Nat)} (hc : c ∈ pairBlock pairs j) :
    c.length = 3 ∧ c.Nodup := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  simp [hd p hp]

private theorem ll (x y : Nat) :
    ((Sum.inl x : Sum Nat Nat) == .inl y) = (x == y) := rfl
private theorem lr (x y : Nat) :
    ((Sum.inl x : Sum Nat Nat) == .inr y) = false := rfl
private theorem rl (x y : Nat) :
    ((Sum.inr x : Sum Nat Nat) == .inl y) = false := rfl
private theorem rr (x y : Nat) :
    ((Sum.inr x : Sum Nat Nat) == .inr y) = (x == y) := rfl

private theorem pair_old (pairs : List (Nat × Nat)) (j x : Nat) :
    (pairBlock pairs j).flatten.count (.inl x) = (endpoints pairs).count x := by
  unfold pairBlock endpoints
  induction pairs with
  | nil => rfl
  | cons p ps ih => simp [List.count_cons, ll, rl, ih]

private theorem single_old (singles : List Nat) (x : Nat) :
    (singleBlock singles).flatten.count (.inl x) = singles.count x := by
  unfold singleBlock
  induction singles with
  | nil => rfl
  | cons a xs ih => simp [List.count_cons, ll, rl, ih]

theorem pair_fresh (pairs : List (Nat × Nat)) (j v : Nat) :
    (pairBlock pairs j).flatten.count (.inr v) = if j = v then pairs.length else 0 := by
  unfold pairBlock
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    simp [List.count_cons, lr, rr, ih]
    split <;> rfl

theorem single_fresh (singles : List Nat) (v : Nat) :
    (singleBlock singles).flatten.count (.inr v) = if v < 2 then singles.length else 0 := by
  unfold singleBlock
  induction singles with
  | nil => simp
  | cons a xs ih =>
    simp [List.count_cons, lr, rr, ih]
    split <;> split <;> split <;> omega

theorem one_correct (pairs : List (Nat × Nat)) (hp : pairs.length = 4)
    (hd : Different pairs) : Correct 1 pairs [] (one pairs) := by
  unfold one
  refine ⟨by simp [pairBlock], fun _ hc => pair_valid hd 0 hc, ?_, ?_⟩
  · intro j
    rw [pair_fresh, hp]
    split <;> split <;> omega
  · intro x
    simp [pair_old]

theorem two_correct (pairs : List (Nat × Nat)) (singles : List Nat)
    (hslots : pairs.length + 2 * singles.length = 8) (hd : Different pairs) :
    Correct 2 pairs singles (two pairs singles) := by
  have heven : pairs.length % 2 = 0 := by omega
  let k := pairs.length / 2
  have ht : (pairs.take (pairs.length / 2)).length = k := by
    rw [List.length_take]; unfold k; omega
  have hb : (pairs.drop (pairs.length / 2)).length = k := by
    rw [List.length_drop]; unfold k; omega
  have hk : k + singles.length = 4 := by unfold k; omega
  unfold two
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, pairBlock, singleBlock, List.length_map, ht, hb]
    omega
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact pair_valid (fun p h => hd p (List.take_subset k pairs h)) 0 hc
    · exact pair_valid (fun p h => hd p (List.drop_subset k pairs h)) 1 hc
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      simp
  · intro j
    simp only [List.flatten_append, List.count_append, pair_fresh, single_fresh, ht, hb]
    split <;> split <;> split <;> omega
  · intro x
    simp only [List.flatten_append, List.count_append, pair_old, single_old]
    have he : endpoints (pairs.take k) ++ endpoints (pairs.drop k) = endpoints pairs := by
      unfold endpoints
      rw [← List.flatMap_append, List.take_append_drop]
    rw [← List.count_append, he]


noncomputable section

variable {profile : List Nat} {P : Nat}

abbrev Pairing (ds : List Nat) (n : Nat) :=
  Fin n → IndexedOldStub ds × IndexedOldStub ds

def used (f : Pairing profile P) : List (IndexedOldStub profile) :=
  (List.finRange P).flatMap fun i => [(f i).1, (f i).2]

def unused (f : Pairing profile P) : List (IndexedOldStub profile) :=
  Finset.univ.toList.filter fun s => decide (s ∉ used f)

def owner (s : IndexedOldStub profile) : Nat := s.1.val

def labels (f : Pairing profile P) : List (Nat × Nat) :=
  (List.finRange P).map fun i => (owner (f i).1, owner (f i).2)

def singlesOf (f : Pairing profile P) : List Nat := (unused f).map owner

def capacity (ds : List Nat) (a : Fin ds.length) : Nat :=
  min (ds.sum / 2) (ds.sum - ds.get a)

theorem matching_of_le (a : Fin profile.length)
    (hmax : ∀ i, profile.get i ≤ profile.get a) (hp : P ≤ capacity profile a) :
    ∃ f : Pairing profile P, IndexedOldStubMatching f := by
  obtain ⟨g, _, hg, _⟩ := P06_UniformIndexedMaximum profile a hmax
  let e : Fin P → Fin (capacity profile a) := Fin.castLE hp
  refine ⟨fun i => g (e i), fun i => hg.1 (e i), ?_⟩
  intro i j b c h
  obtain ⟨hij, hbc⟩ := hg.2 (e i) (e j) b c h
  have hval := congrArg Fin.val hij
  exact ⟨Fin.ext hval, hbc⟩

theorem stub_cover (f : Pairing profile P) (hf : IndexedOldStubMatching f) :
    (used f ++ unused f).Perm Finset.univ.toList := by
  have hu : (used f).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      have hne : (f i).1 ≠ (f i).2 := fun h => hf.1 i (congrArg Sigma.fst h)
      simp [hne]
    · apply (List.nodup_finRange P).pairwise_of_forall_ne
      intro i _ j _ hij
      apply List.disjoint_left.mpr
      intro s hs ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ht
      rcases hs with h | h <;> rcases ht with k | k
      · exact hij (hf.2 i j false false (h.symm.trans k)).1
      · exact hij (hf.2 i j false true (h.symm.trans k)).1
      · exact hij (hf.2 i j true false (h.symm.trans k)).1
      · exact hij (hf.2 i j true true (h.symm.trans k)).1
  have hn : (used f ++ unused f).Nodup := by
    refine List.nodup_append.mpr ⟨hu, (Finset.nodup_toList _).filter _, ?_⟩
    intro s hs t ht he
    subst t
    exact (of_decide_eq_true (List.mem_filter.mp ht).2) hs
  apply (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
  intro s
  simp [unused, Classical.em]

theorem stub_once (f : Pairing profile P) (hf : IndexedOldStubMatching f)
    (s : IndexedOldStub profile) : (used f ++ unused f).count s = 1 := by
  rw [(stub_cover f hf).count_eq]
  exact List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)

private theorem sizes (f : Pairing profile P) (hf : IndexedOldStubMatching f) :
    (labels f).length = P ∧ 2 * P + (singlesOf f).length = profile.sum := by
  have h := (stub_cover f hf).length_eq
  have hu : (used f).length = 2 * P := by
    simp [used, List.length_flatMap, List.map_const', Nat.mul_comm]
  rw [List.length_append, hu] at h
  exact ⟨by simp [labels], by simpa [singlesOf, IndexedOldStub] using h⟩

private theorem different_labels (f : Pairing profile P) (hf : IndexedOldStubMatching f) :
    Different (labels f) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact fun h => hf.1 i (Fin.ext h)

private def fiberEquiv (a : Fin profile.length) :
    {s : IndexedOldStub profile // s.1 = a} ≃ Fin (profile.get a) where
  toFun s := Fin.cast (congrArg profile.get s.2) s.1.2
  invFun k := ⟨⟨a, k⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨v, k⟩, hv⟩
    change v = a at hv
    subst v
    rfl
  right_inv _ := rfl

private theorem all_owner_counts (profile : List Nat) (x : Nat) :
    ((Finset.univ : Finset (IndexedOldStub profile)).toList.map owner).count x =
      profile[x]?.getD 0 := by
  by_cases hx : x < profile.length
  · let a : Fin profile.length := ⟨x, hx⟩
    rw [List.getElem?_eq_getElem hx, List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
        ((Finset.nodup_toList _).filter _), List.toFinset_filter, Finset.toList_toFinset]
    have h := Fintype.card_congr (fiberEquiv a)
    rw [Fintype.card_subtype, Fintype.card_fin] at h
    simpa [Function.comp_def, owner, a, Fin.ext_iff] using h
  · rw [List.getElem?_eq_none (by omega)]
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    exact hx s.1.isLt

theorem owner_counts (f : Pairing profile P) (hf : IndexedOldStubMatching f) (x : Nat) :
    (endpoints (labels f) ++ singlesOf f).count x = profile[x]?.getD 0 := by
  have he : endpoints (labels f) ++ singlesOf f = (used f ++ unused f).map owner := by
    simp [endpoints, labels, singlesOf, used, List.flatMap_map, List.map_flatMap]
  rw [he, ((stub_cover f hf).map owner).count_eq, all_owner_counts]

private theorem zero_sum_iff_counts (ds : List Nat) :
    ds.sum = 0 ↔ ∀ x : Nat, ds[x]?.getD 0 = 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.sum_cons, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨hd, ht⟩ (_ | x)
      · exact hd
      · exact ht x
    · intro h
      exact ⟨h 0, fun x => h (x + 1)⟩

theorem zero_profile (hd : profile.sum = 0) : ProfileFamily profile 0 0 [] := by
  refine ⟨rfl, by simp, by simp, ?_⟩
  intro x
  exact ((zero_sum_iff_counts profile).mp hd x).symm

theorem zero_profile_iff (cs : Family) :
    ProfileFamily profile 0 0 cs ↔ profile.sum = 0 ∧ cs = [] := by
  constructor
  · intro h
    have he := List.eq_nil_of_length_eq_zero h.1
    subst cs
    exact ⟨(zero_sum_iff_counts profile).mpr (fun x => (h.2.2.2 x).symm), rfl⟩
  · rintro ⟨hd, rfl⟩
    exact zero_profile hd

private theorem from_matching (f : Pairing profile P) (hf : IndexedOldStubMatching f)
    {n : Nat} {cs : Family} (hc : Correct n (labels f) (singlesOf f) cs) :
    ProfileFamily profile n (profile.sum - P) cs := by
  obtain ⟨hp, hs⟩ := sizes f hf
  obtain ⟨hl, hv, hn, ho⟩ := hc
  exact ⟨by omega, hv, hn, fun x => (ho x).trans (owner_counts f hf x)⟩

theorem covered_extends {n : Nat} {cs : Family} (hc : FreshCovered n cs) :
    ExtendsAll cs := by
  intro old
  refine ⟨fun _ => rfl, ?_⟩
  intro c h
  obtain ⟨j, _, hj⟩ := hc c h
  exact ⟨.inr j, hj, rfl⟩

private theorem pair_covered (pairs : List (Nat × Nat)) {n j : Nat} (hj : j < n) :
    FreshCovered n (pairBlock pairs j) := by
  intro c hc
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨j, hj, by simp⟩

theorem one_covered (pairs : List (Nat × Nat)) : FreshCovered 1 (one pairs) :=
  pair_covered pairs (by decide)

theorem two_covered (pairs : List (Nat × Nat)) (singles : List Nat) :
    FreshCovered 2 (two pairs singles) := by
  intro c hc
  simp only [two, List.mem_append] at hc
  rcases hc with (h | h) | h
  · exact pair_covered _ (j := 0) (by decide) c h
  · exact pair_covered _ (j := 1) (by decide) c h
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact ⟨0, by decide, by simp⟩

theorem zero_profile_extension (hd : profile.sum = 0) :
    ∃ cs, ProfileFamily profile 0 0 cs ∧ FreshCovered 0 cs ∧ ExtendsAll cs := by
  have hc : FreshCovered 0 [] := by simp [FreshCovered]
  exact ⟨[], zero_profile hd, hc, covered_extends hc⟩

theorem one_profile_extension (a : Fin profile.length)
    (hmax : ∀ i, profile.get i ≤ profile.get a)
    (hd : profile.sum = 8) (hm : capacity profile a = 4) :
    ∃ cs, ProfileFamily profile 1 4 cs ∧ FreshCovered 1 cs ∧ ExtendsAll cs := by
  obtain ⟨f, hf⟩ := matching_of_le (P := 4) a hmax hm.ge
  obtain ⟨hp, hs⟩ := sizes f hf
  have hempty : singlesOf f = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hc := one_correct (labels f) hp (different_labels f hf)
  rw [← hempty] at hc
  have hcov := one_covered (labels f)
  exact ⟨_, by simpa [hd] using from_matching f hf hc, hcov, covered_extends hcov⟩

theorem one_profile (a : Fin profile.length) (hmax : ∀ i, profile.get i ≤ profile.get a)
    (hd : profile.sum = 8) (hm : capacity profile a = 4) :
    ∃ cs, ProfileFamily profile 1 4 cs := by
  obtain ⟨cs, hc, _⟩ := one_profile_extension a hmax hd hm
  exact ⟨cs, hc⟩

theorem two_profile_extension (a : Fin profile.length)
    (hmax : ∀ i, profile.get i ≤ profile.get a)
    (heq : 3 * P + 8 = 2 * profile.sum) (hp : P ≤ capacity profile a) :
    ∃ cs, ProfileFamily profile 2 (profile.sum - P) cs ∧ FreshCovered 2 cs ∧ ExtendsAll cs := by
  obtain ⟨f, hf⟩ := matching_of_le a hmax hp
  obtain ⟨hl, hs⟩ := sizes f hf
  have hcov := two_covered (labels f) (singlesOf f)
  exact ⟨_, from_matching f hf (two_correct _ _ (by omega) (different_labels f hf)),
    hcov, covered_extends hcov⟩

theorem two_profile (a : Fin profile.length) (hmax : ∀ i, profile.get i ≤ profile.get a)
    (heq : 3 * P + 8 = 2 * profile.sum) (hp : P ≤ capacity profile a) :
    ∃ cs, ProfileFamily profile 2 (profile.sum - P) cs := by
  obtain ⟨cs, hc, _⟩ := two_profile_extension a hmax heq hp
  exact ⟨cs, hc⟩

local instance : LawfulBEq (Sum Nat Nat) where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp [ll, lr, rl, rr] at h ⊢ <;> exact h
  rfl := by
    intro a
    cases a <;> simp [ll, rr]

variable {n count : Nat} {cs : Family}

theorem fresh_in_range (h : ProfileFamily profile n count cs)
    {c : List (Sum Nat Nat)} (hc : c ∈ cs) {j : Nat} (hj : Sum.inr j ∈ c) :
    j < n := by
  have hp := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨c, hc, hj⟩)
  rw [h.2.2.1 j] at hp
  split at hp <;> omega

theorem one_unique_fresh (h : ProfileFamily profile 1 count cs)
    (hcov : FreshCovered 1 cs) {c : List (Sum Nat Nat)} (hc : c ∈ cs) :
    c.count (.inr 0) = 1 ∧ ∀ j, Sum.inr j ∈ c → j = 0 := by
  have hu : ∀ j, Sum.inr j ∈ c → j = 0 := by
    intro j hj
    have := fresh_in_range h hc hj
    omega
  obtain ⟨j, _, hj⟩ := hcov c hc
  rw [hu j hj] at hj
  exact ⟨List.count_eq_one_of_mem (h.2.1 c hc).2 hj, hu⟩

theorem one_clause_count (h : ProfileFamily profile 1 count cs)
    (hcov : FreshCovered 1 cs) : count = 4 := by
  have he : cs.map (List.count (.inr 0)) = cs.map (fun _ => 1) :=
    List.map_congr_left fun _ hc => (one_unique_fresh h hcov hc).1
  have hn := h.2.2.1 0
  rw [List.count_flatten, he] at hn
  simpa [List.map_const', h.1] using hn

private theorem count_le_clauses (xs : Family) (x : Sum Nat Nat)
    (hn : ∀ c ∈ xs, c.Nodup) : xs.flatten.count x ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons c tail ih =>
    have ht := ih (fun d hd => hn d (by simp [hd]))
    rw [List.flatten_cons, List.count_append, (hn c (by simp)).count, List.length_cons]
    split <;> omega

theorem deficit_le_count (h : ProfileFamily profile n count cs) (i : Fin profile.length) :
    profile.get i ≤ count := by
  have hl := count_le_clauses cs (.inl i.val) (fun c hc => (h.2.1 c hc).2)
  rw [h.2.2.2, h.1, List.getElem?_eq_getElem i.isLt] at hl
  exact hl

private theorem injected_counts (xs : List Nat) (x : Nat) :
    (xs.map (Sum.inl : Nat → Sum Nat Nat)).count (.inl x) = xs.count x ∧
    (xs.map (Sum.inl : Nat → Sum Nat Nat)).count (.inr x) = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.count_cons, ll, ih.1, ih.2]

theorem profile_total (h : ProfileFamily profile n count cs) :
    3 * count = profile.sum + 4 * n := by
  let olds := (Finset.univ : Finset (IndexedOldStub profile)).toList.map owner
  let news := (List.range n).flatMap fun j => List.replicate 4 (Sum.inr j : Sum Nat Nat)
  have hnew (x : Sum Nat Nat) :
      news.count x = 4 * ((List.range n).map Sum.inr).count x := by
    unfold news
    generalize List.range n = xs
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.map_cons,
        List.count_cons]
      split <;> omega
  have hp : cs.flatten.Perm (olds.map Sum.inl ++ news) := by
    apply List.perm_iff_count.mpr
    intro x
    rw [List.count_append, hnew]
    cases x with
    | inl i =>
      have hz : ((List.range n).map (Sum.inr : Nat → Sum Nat Nat)).count (.inl i) = 0 :=
        List.count_eq_zero.mpr (by simp)
      rw [h.2.2.2, (injected_counts olds i).1, hz, all_owner_counts]
      simp
    | inr j =>
      have he : ((List.range n).map (Sum.inr : Nat → Sum Nat Nat)).count (.inr j) =
          (List.range n).count j := by
        generalize List.range n = xs
        induction xs with
        | nil => rfl
        | cons a xs ih => simp [List.count_cons, rr, ih]
      rw [h.2.2.1, (injected_counts olds j).2, he, List.count_range]
      split <;> simp
  have hl : cs.map List.length = cs.map (fun _ => 3) :=
    List.map_congr_left fun _ hc => (h.2.1 _ hc).1
  have ht := hp.length_eq
  rw [List.length_flatten, hl] at ht
  simpa [olds, news, IndexedOldStub, List.length_flatMap, List.map_const', h.1,
    Nat.mul_comm] using ht

theorem one_necessary (h : ProfileFamily profile 1 count cs) (hcov : FreshCovered 1 cs) :
    count = 4 ∧ profile.sum = 8 ∧
      (∀ i, profile.get i ≤ 4) ∧ (∀ a, capacity profile a = 4) := by
  have hc := one_clause_count h hcov
  have ht := profile_total h
  have hb : ∀ i, profile.get i ≤ 4 := fun i => (deficit_le_count h i).trans_eq hc
  refine ⟨hc, by omega, hb, ?_⟩
  intro a
  unfold capacity
  have := hb a
  omega

theorem one_profile_iff (a : Fin profile.length) (hmax : ∀ i, profile.get i ≤ profile.get a) :
    (∃ k cs, ProfileFamily profile 1 k cs ∧ FreshCovered 1 cs) ↔
      profile.sum = 8 ∧ capacity profile a = 4 := by
  constructor
  · rintro ⟨k, cs, h, hc⟩
    obtain ⟨_, hd, _, hm⟩ := one_necessary h hc
    exact ⟨hd, hm a⟩
  · rintro ⟨hd, hm⟩
    obtain ⟨cs, h, hc, _⟩ := one_profile_extension a hmax hd hm
    exact ⟨4, cs, h, hc⟩

def oldPart (c : List (Sum Nat Nat)) := c.filterMap Sum.getLeft?

private theorem old_part_count (c : List (Sum Nat Nat)) (x : Nat) :
    (oldPart c).count x = c.count (.inl x) := by
  unfold oldPart
  induction c with
  | nil => rfl
  | cons v c ih => cases v <;> simp [List.filterMap_cons, Sum.getLeft?, List.count_cons, ll, ih]

theorem clause_shape (h : ProfileFamily profile n count cs)
    (hcov : FreshCovered n cs) {c : List (Sum Nat Nat)} (hc : c ∈ cs) :
    (∃ a b, a ≠ b ∧ oldPart c = [a, b]) ∨ (∃ a, oldPart c = [a]) ∨
      (oldPart c = [] ∧ 3 ≤ n) := by
  obtain ⟨hl, hn⟩ := h.2.1 c hc
  obtain ⟨j, _, hj⟩ := hcov c hc
  have hr : ∀ i, Sum.inr i ∈ c → i < n := fun _ hi => fresh_in_range h hc hi
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
  cases x <;> cases y <;> cases z <;>
    simp [oldPart, List.filterMap_cons, Sum.getLeft?] at hj hn hr ⊢
  all_goals omega

theorem two_clause_shape (h : ProfileFamily profile 2 count cs)
    (hcov : FreshCovered 2 cs) {c : List (Sum Nat Nat)} (hc : c ∈ cs) :
    (∃ a b, a ≠ b ∧ oldPart c = [a, b]) ∨ (∃ a, oldPart c = [a]) := by
  simpa using clause_shape h hcov hc

def pureCount (xs : Family) : Nat := (xs.map oldPart).count []

private theorem split_old (xs : Family)
    (hs : ∀ c ∈ xs, (∃ a b, a ≠ b ∧ oldPart c = [a, b]) ∨ (∃ a, oldPart c = [a]) ∨
      (oldPart c = [] ∧ 3 ≤ n)) :
    ∃ pairs singles, Different pairs ∧
      pairs.length + singles.length + pureCount xs = xs.length ∧
      (n < 3 → pureCount xs = 0) ∧
      (xs.flatMap oldPart).Perm (endpoints pairs ++ singles) := by
  induction xs with
  | nil => exact ⟨[], [], by simp [Different], rfl, fun _ => rfl, .refl _⟩
  | cons c tail ih =>
    obtain ⟨ps, ss, hd, hl, hz, hp⟩ := ih (fun d h => hs d (by simp [h]))
    rcases hs c (by simp) with ⟨a, b, hab, he⟩ | ⟨a, he⟩ | ⟨he, hn⟩
    · have hu : pureCount (c :: tail) = pureCount tail := by
        simp [pureCount, he]
      refine ⟨(a,b) :: ps, ss, ?_, ?_, by rwa [hu], ?_⟩
      · simpa [Different] using And.intro hab hd
      · rw [hu, List.length_cons, List.length_cons]; omega
      · rw [List.flatMap_cons, he]
        exact (hp.cons b).cons a
    · have hu : pureCount (c :: tail) = pureCount tail := by
        simp [pureCount, he]
      refine ⟨ps, a :: ss, hd, ?_, by rwa [hu], ?_⟩
      · rw [hu, List.length_cons, List.length_cons]; omega
      · rw [List.flatMap_cons, he]
        exact (hp.cons a).trans List.perm_middle.symm
    · have hu : pureCount (c :: tail) = pureCount tail + 1 := by
        simp [pureCount, he]
      refine ⟨ps, ss, hd, ?_, by omega, ?_⟩
      · rw [hu, List.length_cons]; omega
      · simpa [he] using hp

/-- Lift a permutation of owners without identifying repeated occurrences. -/
private theorem lift_owners (xs : List (IndexedOldStub profile)) (ys : List Nat)
    (h : ys.Perm (xs.map owner)) :
    ∃ zs : List (IndexedOldStub profile), zs.Perm xs ∧ zs.map owner = ys := by
  induction ys generalizing xs with
  | nil =>
    have he := h.length_eq
    simp at he
    rw [List.eq_nil_of_length_eq_zero he.symm]
    exact ⟨[], .refl _, rfl⟩
  | cons y ys ih =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (h.mem_iff.mp List.mem_cons_self)
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hs
    have hp : (l ++ s :: r).Perm (s :: (l ++ r)) := List.perm_middle
    obtain ⟨zs, hz, he⟩ := ih (l ++ r) (h.trans (hp.map owner)).cons_inv
    exact ⟨s :: zs, (hz.cons s).trans hp.symm, by simp [he]⟩

private theorem endpoints_length (ps : List (Nat × Nat)) :
    (endpoints ps).length = 2 * ps.length := by
  simp [endpoints, List.length_flatMap, List.map_const', Nat.mul_comm]

private theorem endpoints_get (ps : List (Nat × Nat)) (ss : List Nat)
    (i : Nat) (hi : i < ps.length) :
    (endpoints ps ++ ss)[2*i]? = some ps[i].1 ∧
    (endpoints ps ++ ss)[2*i+1]? = some ps[i].2 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => rw [Nat.mul_succ]; exact ih i (by simpa using hi)

/-- Allocate positions `2*i` and `2*i+1` of the ordered stub list to pair `i`.
The suffix is the complete list of singleton stubs. -/
private theorem indexed_pairs (ps : List (Nat × Nat)) (ss : List Nat)
    (hd : Different ps) (zs : List (IndexedOldStub profile)) (hn : zs.Nodup)
    (he : zs.map owner = endpoints ps ++ ss) :
    ∃ f : Pairing profile ps.length, IndexedOldStubMatching f ∧ labels f = ps := by
  have hl := congrArg List.length he
  rw [List.length_map, List.length_append, endpoints_length] at hl
  let f : Pairing profile ps.length := fun i =>
    (zs[2*i.val]'(by omega), zs[2*i.val+1]'(by omega))
  have hpair (i : Fin ps.length) : (owner (f i).1, owner (f i).2) = ps[i.val] := by
    have hg := endpoints_get ps ss i.val i.isLt
    rw [← he, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at hg
    exact Prod.ext (Option.some.inj hg.1) (Option.some.inj hg.2)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro i heq
    have hne := hd _ (List.getElem_mem i.isLt)
    rw [← hpair i] at hne
    exact hne (congrArg Fin.val heq)
  · intro i j b c hij
    cases b <;> cases c <;>
      simp only [indexedPairEndpoint, f, Bool.false_eq_true, ↓reduceIte,
        hn.getElem_inj_iff] at hij <;> first | omega | exact ⟨Fin.ext (by omega), rfl⟩
  · apply List.ext_getElem
    · simp [labels]
    intro i hi hi'
    simp only [labels, List.getElem_map, List.getElem_finRange]
    exact hpair ⟨i, hi'⟩

/-- Recover the matching from the actual old occurrences. Pure clauses are counted
directly in the input, not inferred from a chosen schedule. -/
theorem profile_matching (h : ProfileFamily profile n count cs) (hcov : FreshCovered n cs) :
    ∃ p, ∃ f : Pairing profile p, IndexedOldStubMatching f ∧
      ∃ ss, (cs.flatMap oldPart).Perm (endpoints (labels f) ++ ss) ∧
        profile.sum = 2 * p + ss.length ∧
        4 * n = p + 2 * ss.length + 3 * pureCount cs ∧
        count = p + ss.length + pureCount cs ∧
        (n < 3 → pureCount cs = 0) := by
  obtain ⟨ps, ss, hd, hl, hz0, hp⟩ :=
    split_old (n := n) cs (fun _ hc => clause_shape h hcov hc)
  let all := (Finset.univ : Finset (IndexedOldStub profile)).toList
  have ho : (cs.flatMap oldPart).Perm (all.map owner) := by
    apply List.perm_iff_count.mpr
    intro x
    rw [List.count_flatMap, all_owner_counts, ← h.2.2.2, List.count_flatten]
    exact congrArg List.sum (List.map_congr_left (fun c _ => old_part_count c x))
  obtain ⟨zs, hz, he⟩ := lift_owners all _ (hp.symm.trans ho)
  obtain ⟨f, hf, hlabels⟩ := indexed_pairs ps ss hd zs
    (hz.nodup_iff.mpr (Finset.nodup_toList _)) he
  have hlen := (hp.symm.trans ho).length_eq
  rw [List.length_append, endpoints_length, List.length_map] at hlen
  have ha : all.length = profile.sum := by simp [all, IndexedOldStub]
  have ht := profile_total h
  rw [h.1] at hl
  refine ⟨ps.length, f, hf, ss, ?_, by omega, by omega, hl.symm, hz0⟩
  rwa [hlabels]

theorem profile_necessary (a : Fin profile.length) (hmax : ∀ i, profile.get i ≤ profile.get a)
    (h : ProfileFamily profile n count cs) (hcov : FreshCovered n cs) :
    ∃ p s l, profile.sum = 2 * p + s ∧ 4 * n = p + 2 * s + 3 * l ∧
      p ≤ capacity profile a ∧ count = p + s + l ∧ l = pureCount cs ∧ (n < 3 → l = 0) := by
  obtain ⟨p, f, hf, ss, _, hd, hn, hc, hz⟩ := profile_matching h hcov
  obtain ⟨_, _, _, hub⟩ := P06_UniformIndexedMaximum profile a hmax
  exact ⟨p, ss.length, pureCount cs, hd, hn, hub p f hf, hc, rfl, hz⟩

theorem profile_slot_bound (a : Fin profile.length) (hmax : ∀ i, profile.get i ≤ profile.get a)
    (h : ProfileFamily profile n count cs) (hcov : FreshCovered n cs) :
    2 * profile.sum - 3 * capacity profile a ≤ 4 * n ∧ (n + profile.sum) % 3 = 0 := by
  obtain ⟨p, s, l, hd, hn, hp, _⟩ := profile_necessary a hmax h hcov
  constructor <;> omega

theorem two_matching (h : ProfileFamily profile 2 count cs) (hcov : FreshCovered 2 cs) :
    ∃ p, ∃ f : Pairing profile p, IndexedOldStubMatching f ∧
      3 * p + 8 = 2 * profile.sum ∧ count = profile.sum - p ∧
      ∃ ss, (cs.flatMap oldPart).Perm (endpoints (labels f) ++ ss) ∧
        ss.length + p = count := by
  obtain ⟨p, f, hf, ss, hp, hd, hn, hc, hz⟩ := profile_matching h hcov
  have := hz (by decide)
  exact ⟨p, f, hf, by omega, by omega, ss, hp, by omega⟩

theorem two_necessary (a : Fin profile.length) (hmax : ∀ i, profile.get i ≤ profile.get a)
    (h : ProfileFamily profile 2 count cs) (hcov : FreshCovered 2 cs) :
    ∃ p, 3 * p + 8 = 2 * profile.sum ∧ p ≤ capacity profile a ∧ count = profile.sum - p := by
  obtain ⟨p, s, l, hd, hn, hp, hc, _, hz⟩ := profile_necessary a hmax h hcov
  have := hz (by decide)
  exact ⟨p, by omega, hp, by omega⟩

theorem two_profile_iff (a : Fin profile.length) (hmax : ∀ i, profile.get i ≤ profile.get a) :
    (∃ k cs, ProfileFamily profile 2 k cs ∧ FreshCovered 2 cs) ↔
      ∃ p, 3 * p + 8 = 2 * profile.sum ∧ p ≤ capacity profile a := by
  constructor
  · rintro ⟨k, cs, h, hc⟩
    obtain ⟨p, he, hp, _⟩ := two_necessary a hmax h hc
    exact ⟨p, he, hp⟩
  · rintro ⟨p, he, hp⟩
    obtain ⟨cs, h, hc, _⟩ := two_profile_extension a hmax he hp
    exact ⟨_, cs, h, hc⟩



end

end SmallFresh


namespace SmallFresh

open P06ExactFourCompletion

/-- Only positive padding clauses containing at least one fresh variable are compared. -/
def Feasible (ds : List Nat) (F : Nat) : Prop :=
  ∃ k cs, ProfileFamily ds F k cs ∧ FreshCovered F cs

def Attained (ds : List Nat) (F : Nat) : Prop :=
  ∃ k cs, ProfileFamily ds F k cs ∧ FreshCovered F cs ∧ ExtendsAll cs

theorem attained_iff (ds : List Nat) (F : Nat) : Attained ds F ↔ Feasible ds F := by
  constructor
  · rintro ⟨k, cs, h, hc, _⟩
    exact ⟨k, cs, h, hc⟩
  · rintro ⟨k, cs, h, hc⟩
    exact ⟨k, cs, h, hc, covered_extends hc⟩

private theorem maximum_index {ds : List Nat} (hne : ds ≠ []) :
    ∃ a : Fin ds.length, (∀ i, ds.get i ≤ ds.get a) ∧ maxCapacity ds = capacity ds a := by
  have hm := List.max?_eq_some_max hne
  obtain ⟨hm', hu⟩ := List.max?_eq_some_iff.mp hm
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp hm'
  refine ⟨a, fun i => ?_, ?_⟩
  · rw [ha]
    exact hu _ (ds.get_mem i)
  · rw [maxCapacity, capacity, hm, ha]
    rfl

private theorem realized_attained {ds : List Nat} {M F : Nat}
    (h : RealizedLargeFresh ds M F) : Attained ds F := by
  obtain ⟨p, r, l, hf, ps, ss, _, _, ho, hn, hc, hcov, he⟩ := h.formula_extension
  exact ⟨_, completeFormula ds F p r l hf ps ss, ⟨rfl, hc, hn, ho⟩, hcov, he⟩

/-- With no old owners every clause is a residual bucket. -/
private theorem empty_realized (F : Nat) (hf : 3 ≤ F) (hr : F % 3 = 0) :
    RealizedLargeFresh [] 0 F := by
  let l := 4 * F / 3
  have hpos : 0 < F := by omega
  have hs : 0 + 3 * l = 4 * F := by unfold l; omega
  have hp : (usedOldStubPositions (profile := []) [] []).Perm (List.range [].sum) := by
    simp [usedOldStubPositions]
  obtain ⟨ho, hn, hc⟩ := complete_formula_certificate [] F 0 0 l hpos [] [] hf rfl rfl hs hp
    (by simp)
  refine ⟨0, 0, l, hpos, [], [], hf, le_rfl, rfl, rfl, hs, hp, by simp, ho, ?_, hc⟩
  intro v
  split
  · exact hn v (by assumption)
  · exact complete_formula_fresh_outside [] F 0 0 l hpos [] [] hf rfl rfl hs v (by omega)

theorem large_profile_iff (ds : List Nat) (F : Nat) (hf : 3 ≤ F) :
    Feasible ds F ↔ 2 * ds.sum - 3 * maxCapacity ds ≤ 4 * F ∧ F % 3 = (2 * ds.sum) % 3 := by
  by_cases hne : ds = []
  · subst ds
    constructor
    · rintro ⟨k, cs, h, _⟩
      have ht := profile_total h
      simp [maxCapacity] at ht ⊢
      omega
    · rintro ⟨_, hr⟩
      exact (attained_iff _ _).mp (realized_attained (empty_realized F hf (by simpa using hr)))
  obtain ⟨a, hm, ha⟩ := maximum_index hne
  rw [ha]
  constructor
  · rintro ⟨k, cs, h, hc⟩
    obtain ⟨p, s, l, hd, hn, hp, _⟩ := profile_necessary a hm h hc
    constructor <;> omega
  · rintro ⟨hb, hr⟩
    have hreal := ((large_fresh_formula_optimum ds a hm).1 F).mpr ⟨hf, hb, hr⟩
    exact (attained_iff _ _).mp (realized_attained hreal)

theorem zero_feasible_iff (ds : List Nat) : Feasible ds 0 ↔ ds.sum = 0 := by
  constructor
  · rintro ⟨k, cs, h, hc⟩
    have he : cs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hmem
      obtain ⟨j, hj, _⟩ := hc c hmem
      omega
    have hl := h.1
    rw [he, List.length_nil] at hl
    subst k
    exact ((zero_profile_iff cs).mp h).1
  · intro hd
    exact (attained_iff _ _).mp ⟨0, zero_profile_extension hd⟩

private theorem minimum_spec (ds : List Nat) (a : Fin ds.length)
    (hm : ∀ i, ds.get i ≤ ds.get a) :
    let f := minimumFor ds.sum (capacity ds a)
    Attained ds f ∧ ∀ g, Feasible ds g → f ≤ g := by
  have hz := zero_feasible_iff ds
  have ho : Feasible ds 1 ↔ ds.sum = 8 ∧ capacity ds a = 4 := one_profile_iff a hm
  have ht : Feasible ds 2 ↔ 3 * ((2 * ds.sum - 8) / 3) + 8 = 2 * ds.sum ∧
      (2 * ds.sum - 8) / 3 ≤ capacity ds a := by
    rw [Feasible, two_profile_iff a hm]
    constructor
    · rintro ⟨p, he, hp⟩
      constructor <;> omega
    · rintro ⟨he, hp⟩
      exact ⟨_, he, hp⟩
  dsimp only [minimumFor]
  split
  · exact ⟨(attained_iff _ _).mpr (hz.mpr (by assumption)), fun _ _ => Nat.zero_le _⟩
  next hzero =>
    have ng0 : ¬Feasible ds 0 := fun h => hzero (hz.mp h)
    split
    · refine ⟨(attained_iff _ _).mpr (ho.mpr (by assumption)), ?_⟩
      intro g hg
      have : g ≠ 0 := fun he => ng0 (he ▸ hg)
      omega
    next hone =>
      have ng1 : ¬Feasible ds 1 := fun h => hone (ho.mp h)
      split
      · refine ⟨(attained_iff _ _).mpr (ht.mpr (by assumption)), ?_⟩
        intro g hg
        have : g ≠ 0 := fun he => ng0 (he ▸ hg)
        have : g ≠ 1 := fun he => ng1 (he ▸ hg)
        omega
      next htwo =>
        obtain ⟨hiff, hreal, hleast⟩ := large_fresh_formula_optimum ds a hm
        refine ⟨realized_attained hreal, ?_⟩
        intro g hg
        have : g ≠ 0 := fun he => ng0 (he ▸ hg)
        have : g ≠ 1 := fun he => ng1 (he ▸ hg)
        have : g ≠ 2 := fun he => htwo (ht.mp (he ▸ hg))
        obtain ⟨k, cs, h, hc⟩ := hg
        obtain ⟨hb, hr⟩ := profile_slot_bound a hm h hc
        exact hleast g ((hiff g).mpr ⟨by omega, hb, by omega⟩)

/-- Global minimum among positive fresh-covered padding families, not among
unrestricted semantic extensions. Competitors need not follow any schedule. -/
theorem full_optimum (ds : List Nat) :
    (∃ k cs, ProfileFamily ds (fullMinimum ds) k cs ∧ FreshCovered (fullMinimum ds) cs ∧
      ExtendsAll cs) ∧
    ∀ g k cs, ProfileFamily ds g k cs → FreshCovered g cs → fullMinimum ds ≤ g := by
  by_cases h : ds = []
  · subst ds
    exact ⟨⟨0, zero_profile_extension rfl⟩, fun g _ _ _ _ => Nat.zero_le g⟩
  obtain ⟨a, hm, ha⟩ := maximum_index h
  unfold fullMinimum
  rw [ha]
  obtain ⟨hw, hl⟩ := minimum_spec ds a hm
  exact ⟨hw, fun g k cs hp hc => hl g ⟨k, cs, hp, hc⟩⟩


end SmallFresh


noncomputable section

namespace SmallFresh

private theorem clause_inert (clause : List (Sum Nat Nat))
    (h : ∃ j, Sum.inr j ∈ clause) :
    InertIPS.freshOne (clausePoly clause) = 0 := by
  obtain ⟨j, hj⟩ := h
  induction clause with
  | nil => simp at hj
  | cons x xs ih =>
    rcases List.mem_cons.mp hj with he | ht
    · subst x
      simp [clausePoly, InertIPS.freshOne]
    · have htail := ih ht
      simp only [clausePoly, List.map_cons, List.prod_cons,
        InertIPS.freshOne, map_mul] at htail ⊢
      rw [htail]
      simp

theorem fresh_covered_ips {n : Nat} {cs : Family} (hc : FreshCovered n cs) :
    IPSInvariant n cs := by
  intro I old
  apply P06_InertPaddingPreservesIPSDegree
  intro j
  cases j with
  | inl i =>
      apply clause_inert
      obtain ⟨v, _, hv⟩ := hc (cs.get i) (List.get_mem cs i)
      exact ⟨v, hv⟩
  | inr i =>
      simp [addedSources, freshBooleanSource, InertIPS.freshOne]

theorem fresh_covered_sat_equivalent {n : Nat} {cs : Family} (hc : FreshCovered n cs) :
    SatEquivalent cs := by
  intro original
  constructor
  · rintro ⟨old, ho⟩
    refine ⟨extendTrue old, ho, ?_⟩
    intro c hmem
    obtain ⟨j, _, hj⟩ := hc c hmem
    exact ⟨.inr j, hj, rfl⟩
  · rintro ⟨a, ha, _⟩
    exact ⟨fun i => a (.inl i), ha⟩

end SmallFresh

theorem solution : SmallFresh.GlobalStatement := by
  intro ds
  obtain ⟨⟨k, cs, hp, hc, he⟩, hmin⟩ := SmallFresh.full_optimum ds
  refine ⟨⟨k, cs, hp, hc, he, ?_, ?_⟩, hmin⟩
  · exact SmallFresh.fresh_covered_sat_equivalent hc
  · exact SmallFresh.fresh_covered_ips hc

#print axioms solution
