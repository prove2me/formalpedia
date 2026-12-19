-- Prove2me | solution 1 for P06_ExactFourGeneralAssembly
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T19:33:25.462045+00:00
-- url     : https://prove2.me/submissions/7f0b43d8-4445-491c-8126-c55543a046ac

import Definitions.hex_30.hex_9f.Def_P06_ExactFourAssemblyModel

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

#print axioms bucket_positions_perm_range
#print axioms old_stub_owner_count
#print axioms residual_fresh_only_clause_family_count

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

#print axioms complete_formula_old_count
#print axioms ledger_residual_padding
#print axioms complete_formula_clause_valid
#print axioms complete_formula_certificate
#print axioms positional_mixed_fresh_stream
#print axioms complete_formula_fresh_degree_four

end P06ExactFourCompletion


theorem solution : P06ExactFourCompletion.AssemblyStatement := by
  intro profile F P H L hF pairs singletons hThree hP hH hSlots hcover hdist
  exact P06ExactFourCompletion.complete_formula_certificate
    profile F P H L hF pairs singletons hThree hP hH hSlots hcover hdist

#print axioms solution
