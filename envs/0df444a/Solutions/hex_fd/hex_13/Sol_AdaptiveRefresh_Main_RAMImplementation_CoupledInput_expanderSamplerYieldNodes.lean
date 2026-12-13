-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.CoupledInput.expanderSamplerYieldNodes
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T00:04:10.231283+00:00
-- url     : https://prove2.me/submissions/ee15b7ad-bfd8-4205-ac3a-7bb2d52c348b

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_7b.hex_a7.Thm_AdaptiveRefresh_Main_RAMImplementation_CoupledInput_reference_query_eq

import Theorems.hex_d1.hex_53.Thm_AdaptiveRefresh_Main_RAMImplementation_IncidentForestInv_after_delete_edge

import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running

import Theorems.hex_72.hex_62.Thm_AdaptiveRefresh_Main_RAMImplementation_heapUpdatePath_marks

import Theorems.hex_9c.hex_d0.Thm_AdaptiveRefresh_Main_RAMImplementation_maxHeapInv_root

import Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree

import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate

import Theorems.hex_33.hex_2d.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_01

import Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02

import Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04

import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05

import Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06

import Theorems.hex_34.hex_f3.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_07

import Theorems.hex_3d.hex_ab.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_08

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay
end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem AdaptiveRefresh.Main.RAMImplementation.BudgetReplay.refreshRun_live_deletion_bounds : type_of% (@And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04)) := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04)

private theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.YieldInfo.bound : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))

private theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.align_repair : type_of% (@And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01)) := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01)

private theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.aligned_initial : type_of% (@AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_08) := @AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_08

private theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.initial_output_work : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04)))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04)))

private theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.updated_output_work : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))

private theorem AdaptiveRefresh.Main.RAMImplementation.activeLeaves_live_degree : type_of% (@And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)) := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)

private theorem AdaptiveRefresh.Main.RAMImplementation.degreeVertexUpdateCode_correct : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02))

private theorem AdaptiveRefresh.Main.RAMImplementation.onlineDeletion_full : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairChoiceCode_correct : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04))))))

private theorem AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_correct_with_trace : type_of% (@AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_07) := @AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_07

private theorem AdaptiveRefresh.Main.RAMImplementation.repairSubroutine_length : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06)))))

private theorem AdaptiveRefresh.Main.RAMImplementation.sampledGraphInv_congr_below : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem onlineStep_drawCount_mono (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.history.2.2.length ≤ (onlineStep P n m b T η G dec S ω s).history.2.2.length := by
  unfold onlineStep
  dsimp only
  split
  · exact le_rfl
  · split <;> first | exact le_rfl | simp only [List.length_append,List.length_singleton]; omega | skip
    split
    · exact le_rfl
    · split <;> exact le_rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_le {node x : ℕ} (hx : x ∈ heapUpdatePath node) : x ≤ node := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · exact (ih (n/2) (by omega) ht).trans (by omega)

private theorem heapUpdatePath_nodup (node : ℕ) : (heapUpdatePath node).Nodup := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath]
    split
    · simp
    · apply List.nodup_cons.mpr
      refine ⟨fun hx => ?_, ih (n/2) (by omega)⟩
      have := heapUpdatePath_le hx
      omega

private theorem heapUpdatePath_chain (parents : ℕ → ℕ) (base node : ℕ)
    (hlinks : ∀ x ∈ heapUpdatePath node, parents (base+x) = x/2) :
    RankParentChain parents base node (heapUpdatePath node) := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hlinks ⊢
    split at hlinks
    · rename_i hzero
      simp [hzero,RankParentChain]
    · rename_i hpos
      simp only [if_neg hpos,RankParentChain]
      refine ⟨trivial, by omega, ?_⟩
      rw [hlinks n List.mem_cons_self]
      exact ih (n/2) (by omega) (fun x hx => hlinks x (List.mem_cons_of_mem _ hx))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampledGraph_readOutput {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {s : ArithmeticState} (hinv : SampledGraphInv b G H halves w s.nm s.rm) :
    readOutput s = H.map fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩
      ⟨e.id, e.u, e.v, w idx⟩ := by
  unfold readOutput
  refine List.ext_getElem ?_ ?_
  · simp [hinv.len_eq]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range, hinv.len_eq] at hk1
    have ho := hinv.out_edge k hk1
    have hmem : H[k] < G.length := hinv.memG _ (List.getElem_mem hk1)
    have hgd : G.getD H[k] ⟨0, 0, 0, 0⟩ = G[H[k]] := by
      simp [List.getD_eq_getElem?_getD, hmem]
    simp only [List.getElem_map, List.getElem_range, hgd]
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ValidActiveTree.of_agree_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · change rm' (base + node) = _
      have hn : node < 2 ^ (d + 1) * (node + 1) := by
        have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [hrm node hn]; exact hv.1
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1) := hx
        _ ≤ 2 ^ d * (2 * node + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 2 ^ d * (node + 1) := by ring
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1 + 1) := hx
        _ = 2 * 2 ^ d * (node + 1) := by ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem refreshRun_eq_of_stopped (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j)
    (h : (budgetRefreshRun K m n G η t false S ω i).stopped = true) :
    budgetRefreshRun K m n G η t false S ω j = budgetRefreshRun K m n G η t false S ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, budgetRefreshRun, ih]
    simp [budgetRefreshStep, h]

end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem capacity_bits_le_log (m : ℕ) :
    (1 : ℝ) + ((max 2 m).log2 : ℝ) ≤ 2 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2:ℝ)^M.log2 ≤ (M:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
  change 1 + (M.log2 : ℝ) ≤ 2*(1+Real.log (M:ℝ))
  linarith

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem vertexTreeBase_separate {arena d u v x y : ℕ} (hne : u ≠ v)
    (hx : x < 2^d*2) (hy : y < 2^d*2) :
    vertexTreeBase arena d u+x ≠ vertexTreeBase arena d v+y := by
  let stride := 2^d*2
  have monotone (i j : ℕ) (h : i < j) : i*stride+stride ≤ j*stride := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem foldl_max_cast (l : List ℕ) (a : ℕ) :
    (l.map (Nat.cast : ℕ → ℝ)).foldl max (a : ℝ) = ((l.foldl max a : ℕ) : ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ← Nat.cast_max]
    exact ih (max a x)

private theorem degree_eq_incident_length (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    degree n G u = ((incident G u.val).length : ℝ) := by
  induction G with
  | nil => simp [degree, SpectralSparsify.Sampling.wDegree, pairWeights, incident]
  | cons e es ih =>
    have hG' : ValidGraph n es :=
      ⟨(List.nodup_cons.mp hG.1).2, fun f hf => hG.2 f (List.mem_cons_of_mem e hf)⟩
    have hw' : ∀ f ∈ es, f.weight = 1 := fun f hf => hw f (List.mem_cons_of_mem e hf)
    have ihe := ih hG' hw'
    obtain ⟨heu, hev, heuv, _⟩ := hG.2 e List.mem_cons_self
    have hew : e.weight = 1 := hw e List.mem_cons_self
    have hsplit : degree n (e :: es) u = degree n es u +
        ∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0 := by
      change (∑ v : Fin n, pairWeights n (e :: es) u v) =
        (∑ v : Fin n, pairWeights n es u v) + _
      simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      ring
    have hterm : (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0) = if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      by_cases h1 : e.u = u.val
      · rw [if_pos (Or.inl h1), Finset.sum_eq_single ⟨e.v, hev⟩]
        · simp [h1, hew]
        · intro v _ hvne
          have hvu : v.val ≠ e.v := fun h => hvne (Fin.ext h)
          have hu_ne : e.v ≠ u.val := by omega
          simp [hvu.symm, hu_ne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases h2 : e.v = u.val
        · rw [if_pos (Or.inr h2), Finset.sum_eq_single ⟨e.u, heu⟩]
          · simp [h2, hew]
          · intro v _ hvne
            have hvu : v.val ≠ e.u := fun h => hvne (Fin.ext h)
            simp [h1, hvu.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg (by tauto), Finset.sum_eq_zero]
          intro v _; simp [h1, h2]
    rw [hsplit, hterm, ihe]
    unfold incident
    by_cases hinc : e.u = u.val ∨ e.v = u.val
    · simp [hinc, add_comm]
    · simp [hinc]

private theorem initialMaxDegree_eq_natMax (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G =
      (((List.range n).map fun u => (incident G u).length).foldl max 0 : ℕ) := by
  unfold initialMaxDegree
  have hof : List.ofFn (degree n G) =
      (List.range n).map (fun u => ((incident G u).length : ℝ)) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact degree_eq_incident_length n G hG hw ⟨i, by simpa using hi1⟩
  rw [hof, show (fun u => ((incident G u).length : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun u => (incident G u).length) from rfl,
    ← List.map_map, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, foldl_max_cast]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem mem_le_foldl_max_nat {x a : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  have fold_le (z : ℕ) (m : List ℕ) : z ≤ m.foldl max z := by
    induction m generalizing z with
    | nil => exact le_rfl
    | cons w ws ihw => exact (le_max_left z w).trans (ihw _)
  induction l generalizing a with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a _).trans (fold_le _ ys)
    · exact ih hmem

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem halves_length_lt_pow {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (v : Fin b.n) :
    (halves v.val).length ≤ 2 * b.m := by
  have hnodup : (halves v.val).Nodup := (hinv.half_inv v.val v.isLt).nodup
  have hsub : (halves v.val).toFinset ⊆ ((List.range (2 * b.m)).map (· + 1)).toFinset := by
    intro h hh
    rw [List.mem_toFinset] at hh ⊢
    obtain ⟨j, _, hjG, hdir⟩ := (hinv.half_spec v.val v.isLt h).mp hh
    have hjm : j < b.m := hjG.trans_le hinv.gm
    have hpos : 1 ≤ h ∧ h ≤ 2 * b.m := by rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact List.mem_map.mpr ⟨h - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard.trans (by simpa using List.toFinset_card_le ((List.range (2 * b.m)).map (· + 1)))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_head {p : ℕ} (hp : 0 < p) : p ∈ heapUpdatePath p := by
  rw [heapUpdatePath, if_neg (by omega)]
  exact List.mem_cons_self

private theorem heapLeafUpdateCode_length : heapLeafUpdateCode.length = 28 := by
  simp [heapLeafUpdateCode, counterPathKernel, counterSummaryKernel]

private theorem degreeVertexUpdateCode_length : degreeVertexUpdateCode.length = 62 := by
  simp [degreeVertexUpdateCode, natToRealKernel, heapLeafUpdateCode_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem arithmeticAt_pc_zero_eq (off : ℕ) (x : ArithmeticState) (hx : x.pc = off) :
    arithmeticAt off { x with pc := 0 } = x := by
  rcases x with ⟨pc, nr, rr, nm, rm, halted⟩
  simp [arithmeticAt] at hx ⊢
  exact hx.symm

private theorem filter_getD_sublist (G : Graph) (liveBool : ℕ → Bool) :
    (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).Sublist G := by
  have hsub : ((List.range G.length).filter liveBool).Sublist (List.range G.length) := List.filter_sublist
  have hm := hsub.map (fun j => G.getD j ⟨0, 0, 0, 0⟩)
  have hG : (List.range G.length).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) = G := by
    apply List.ext_getElem (by simp)
    intro i _ h2
    simp [List.getD_eq_getElem?_getD, h2]
  rwa [hG] at hm

set_option maxRecDepth 8192 in
private theorem heapInitFront_nil_length (K : ℕ) : (heapInitFront K []).length = 532 := by
  have len409 : (forestInitFront K []).length = 409 := by
    have len294 : (indexedScanFront K []).length = 294 := rfl
    have hbf : buildForestEntry.length = 48 := rfl
    have hfa : forestAddressCode.length = 15 := rfl
    have hfp : forestParentCode.length = 11 := rfl
    have hfl : forestLeafTablesCode.length = 9 := rfl
    have hfc : (forestCapacityCode K).length = 28 := by
      simp [forestCapacityCode, placedArithBlock, log2Kernel, forestParamCode]
    have lenPre : (forestInitPrefix K).length = 115 := by
      simp [forestInitPrefix, placedOnlineBlock, forestPrepOnline, forestBuildArith,
        hfc, hfa, hfp, hfl, hbf]
    have hlay : forestInitFront K [] = indexedScanFront K [] ++
        (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) := by
      simp only [forestInitFront, forestInitTail, indexedScanFront, sampledScanFront,
        List.append_nil, List.append_assoc]
    rw [hlay, List.length_append, List.length_map, len294, lenPre]
  have h123 : heapInitCode.length = 123 := by
    simp [heapInitCode, heapAddrCode, counterHeapInitCode, degreeHeapInitCode]
    decide
  have hsplit : heapInitFront K [] =
      forestInitFront K [] ++ heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) := by
    simp only [heapInitFront, heapInitTail, forestInitFront, forestInitTail,
      indexedScanFront, sampledScanFront, List.append_nil, List.append_assoc]
  rw [hsplit, List.length_append, List.length_map, len409, h123]

private theorem sampledRefreshProgram_split_tail (K : ℕ) :
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail := by
  simp [sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail,
    forestInitTail, indexedScanFront, sampledScanFront, List.append_assoc]

private theorem vertexTreeBase_end_le (arena d n u : ℕ) (hu : u < n) :
    vertexTreeBase arena d u + 2 ^ (d + 1) ≤ arena + n * (2 * 2 ^ d) := by
  have h1 : (u + 1) * (2 * 2 ^ d) ≤ n * (2 * 2 ^ d) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
  have h2 : u * (2 ^ d * 2) + 2 ^ (d + 1) = (u + 1) * (2 * 2 ^ d) := by
    rw [Nat.succ_mul, pow_succ]; ring
  dsimp [vertexTreeBase]
  rw [Nat.add_assoc, h2]
  exact Nat.add_le_add_left h1 arena

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem DrawTick.extend {step s k draw pc test} (h : DrawTick step s k draw pc test)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total) :
    DrawTick step z total draw pc test := by
  obtain ⟨t,ht,hs⟩ := h
  exact ⟨t+before,by omega,by simpa only [Function.iterate_add_apply,he] using hs⟩

private theorem RepairDrawTrace.extend {step s k draw q ω len} (h : RepairDrawTrace step s k draw q ω len)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total) :
    RepairDrawTrace step z total draw q ω len :=
  ⟨h.counter.extend he hk,fun j rem hj => (h.gaps j rem hj).extend he hk⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem deliver_dec_some {n m b : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m b true G msg = some G') :
    ∃ id, msg = ([1, id], []) ∧ (∃ e ∈ G, e.id = id) ∧
      G' = G.filter (fun e => e.id ≠ id) := by
  unfold deliver at h
  split at h
  · simp at h
  · rename_i id
    split at h
    · exact ⟨id, rfl, ‹_›, (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

private theorem degree_filter_id_ne_eq {n : ℕ} (L : Graph) (id : ℕ) (e : Edge) (w : Fin n)
    (he_mem : e ∈ L) (hnd : (L.map Edge.id).Nodup) (hid : e.id = id)
    (hwu : w.val ≠ e.u) (hwv : w.val ≠ e.v) :
    degree n (L.filter (fun x => decide (x.id ≠ id))) w = degree n L w := by
  unfold degree SpectralSparsify.Sampling.wDegree pairWeights
  congr 1
  funext v
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons]
    have hnd_cons : a.id ∉ as.map Edge.id ∧ (as.map Edge.id).Nodup := List.nodup_cons.mp hnd
    by_cases hai : a.id = id
    · have hae : a = e := by
        rcases List.mem_cons.mp he_mem with rfl | hmem
        · rfl
        · exfalso
          exact hnd_cons.1 (List.mem_map.mpr ⟨e, hmem, hid.trans hai.symm⟩)
      subst hae
      rw [if_neg (by simp [hai]), List.map_cons, List.sum_cons]
      have hsub : as.filter (fun x => decide (x.id ≠ id)) = as := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro hbad
        exact hnd_cons.1 (List.mem_map.mpr ⟨x, hx, hbad.trans hai.symm⟩)
      rw [hsub]
      simp [hwu, hwv, hwu.symm, hwv.symm]
    · have he_tail : e ∈ as := (List.mem_cons.mp he_mem).resolve_left (fun h => hai (h ▸ hid))
      rw [if_pos (by simp [hai])]
      simp only [List.map_cons, List.sum_cons]
      rw [ih he_tail hnd_cons.2]

private theorem filter_liveBool_erase (G : Graph) (liveBool : ℕ → Bool) (idx id : ℕ)
    (hnd : (G.map Edge.id).Nodup) (hidx : idx < G.length) (hid : G[idx].id = id) :
    ((List.range G.length).filter (Function.update liveBool idx false)).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) =
      (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).filter (fun e => decide (e.id ≠ id)) := by
  have hf : ∀ j ∈ List.range G.length,
      (G.getD j ⟨0, 0, 0, 0⟩).id = id ↔ j = idx := by
    intro j hj
    have hjlt := List.mem_range.mp hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
    constructor
    · intro h
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨j, by simp [hjlt]⟩ : Fin (G.map Edge.id).length) = ⟨idx, by simp [hidx]⟩ :=
        hinj (by simp [List.getElem_map, h, hid])
      exact Fin.val_eq_of_eq hfin
    · rintro rfl; exact hid
  rw [List.filter_map]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro j hj
  dsimp [Function.comp]
  simp only [hf j hj]
  by_cases hji : j = idx
  · simp [hji, Function.update]
  · simp [Function.update_of_ne hji, hji, Bool.and_comm]

private theorem sampledBatchPost_of_match (flag : Bool) {G incidentEdges : Graph} {edges ranks : List ℕ}
    (hl : edges.length = ranks.length)
    (he : edges.map (fun i => G.getD i ⟨0,0,0,0⟩) = ranks.map (fun r => incidentEdges.getD r ⟨0,0,0,0⟩)) :
    sampledBatchPost flag G incidentEdges edges ranks := by
  cases flag
  · exact hl
  · exact ⟨hl,he⟩

private theorem withDrawTrace_intro (flag : Bool) {trace post : Prop} (ht : trace) (hp : post) :
    withDrawTrace flag trace post := by cases flag <;> first | exact hp | exact ⟨ht,hp⟩

set_option maxHeartbeats 3000000 in
/-- A single logical iteration of `sampledRefreshProgram K` starting from PC `532`:
- If `counterChoice` or `degreeChoice` is `some u`, runs `repairSubroutine` on `u`.
- Otherwise (`Completed`), executes `.yield`; either terminates (`done = true`), or
  reads deletion `id`, updates incident trees and `v`'s degree score, and runs
  `repairSubroutine` on `u`. -/
private theorem sampledLoopStep (withEdges withTrace : Bool) (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv : SampledLoopInv K n m T η G s H halves w liveBool ref)
    (houts : s.outputs.length = ref.deletions) :
    let d := (max 2 m).log2 + 1
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let P := sampledRefreshProgram K
    match counterChoice Δ false ref with
    | some u =>
      let len := (incident ref.live u.val).length
      let drawCtr := ω s.history.2.2.length
      let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
      let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
      let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
        (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
        ((5 + 93 * (halves u.val).length) + 5 +
          (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
          (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
        1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
      ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
        let t := (onlineStep P n m 0 T η G true S ω)^[k] s
        let ref' := { ref with H := readOutput t.machine, estimated := est' }
        SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
        t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
        t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
        t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
        H'.Perm (H_rem ++ selectedEdges) ∧
        H_rem.Perm (H.filter (fun idx =>
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
        withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
        (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
        est' = (contract u true false drawCtr ref).estimated
    | none => match degreeChoice η Δ ref with
      | some u =>
        let len := (incident ref.live u.val).length
        let drawCtr := ω s.history.2.2.length
        let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
        let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
        let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
          (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
          ((5 + 93 * (halves u.val).length) + 5 +
            (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
            (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
          1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
        ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
          let t := (onlineStep P n m 0 T η G true S ω)^[k] s
          let ref' := { ref with H := readOutput t.machine, estimated := est' }
          SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
          t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
          t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
          t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
          H'.Perm (H_rem ++ selectedEdges) ∧
          H_rem.Perm (H.filter (fun idx =>
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
          withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
          (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
          est' = (contract u false false drawCtr ref).estimated
      | none =>
        ∃ ky ≤ 8,
          let sY := (onlineStep P n m 0 T η G true S ω)^[ky] s
          let next := onlineStep P n m 0 T η G true S ω sY
          sY.work = s.work + ky ∧ sY.history = s.history ∧ sY.G = s.G ∧
          sY.outputs = s.outputs ∧ sY.message = s.message ∧
          next.outputs = s.outputs ++ [⟨ref.live, ref.H, sY.work + 1⟩] ∧
          (if T ≤ ref.deletions ∨ deliver n m 0 true ref.live (S (queryPacket sY)) = none then
            next.done = true
          else
            ∃ (id idx : ℕ) (e : Edge) (hu : e.u < n),
              S (queryPacket sY) = ([1, id], []) ∧ e ∈ ref.live ∧ e.id = id ∧
              ∃ hidx : idx < G.length, G[idx] = e ∧ liveBool idx = true ∧
              let live' := ref.live.filter (fun x => decide (x.id ≠ id))
              let liveBool' := Function.update liveBool idx false
              let u : Fin n := ⟨e.u, hu⟩
              let len := (incident live' u.val).length
              let drawCtr := ω s.history.2.2.length
              let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
              let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
              let wb := (6 * (2 * (d + 1)) + 22) + (4 + stepDeg) +
                (1 + (30 * (d + 1) + 9 * d + 52) +
                  (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
                  ((5 + 93 * (halves u.val).length) + 5 +
                    (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
                    (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
                  1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
              ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
                let t := (onlineStep P n m 0 T η G true S ω)^[k] next
                let ref' := { ref with live := live', H := readOutput t.machine, estimated := est', deletions := ref.deletions + 1 }
                SampledLoopInv K n m T η G t H' halves' w' liveBool' ref' ∧
                t.work = next.work + k ∧ t.outputs = next.outputs ∧
                t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
                H'.Perm (H_rem ++ selectedEdges) ∧
                H_rem.Perm (H.filter (fun idx =>
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
                withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) next k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident live' u.val) selectedEdges selected) ∧
                (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool' idx = true ∧
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
                est' = (contract u false false drawCtr { ref with live := live', deletions := ref.deletions + 1 }).estimated) := by
  dsimp only
  let P := sampledRefreshProgram K
  let b := canonicalSampledBases n m
  let d := (max 2 m).log2 + 1
  let width := 2 ^ d
  let stride := 2 * width
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  have hcap_m : m < width := (le_max_right 2 m).trans_lt Nat.lt_log2_self
  have hcap_G : G.length ≤ width := hm.trans hcap_m.le
  have hle_n : n ≤ width := hdense.le.trans hcap_G
  have hpos_n : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'; have hG_ne : G ≠ [] := by rintro rfl; simp at hdense
    rcases List.exists_mem_of_ne_nil G hG_ne with ⟨e, he⟩; exact Nat.not_lt_zero _ (hg.2 e he).1
  obtain ⟨uMax, hcu_val, hcu_win, hcu_le, hcu_min⟩ :=
    maxHeapInv_root hpos_n hle_n hinv.est_nonneg hinv.counter_heap
  obtain ⟨vMax, hdv_val, hdv_win, hdv_le, hdv_min⟩ :=
    maxHeapInv_root hpos_n hle_n (fun _ => by unfold degreeViolationScore; split_ifs <;> norm_num) hinv.degree_heap
  let a0 : ArithmeticState := { s.machine with pc := 0 }
  obtain ⟨k0, hk0, hh0, hnm0, hrm0, hnr0, hrr0, hbranch⟩ :=
    repairChoiceCode_correct ref η Δ a0 uMax vMax hcu_le hcu_min hdv_le hdv_min
      rfl hinv.halted_eq hinv.rr140 (hinv.nr140.symm ▸ hcu_val) (hinv.nr140.symm ▸ hcu_win)
      (hinv.nr141.symm ▸ hdv_val) (hinv.nr141.symm ▸ hdv_win)
  let before532 := heapInitFront K []
  have hlen532 : before532.length = 532 := heapInitFront_nil_length K
  let suffix532 := [.core (.jump 544), .core (.jump 544), .core (.jump 1270)] ++ repairSubroutine ++ yieldSubroutine
  have hP532 : placedOnlineBlock before532 repairChoiceCode suffix532 = P := by
    simp [placedOnlineBlock, before532, suffix532, P, sampledRefreshProgram_split_tail,
      sampledLoopTail, List.append_assoc, hlen532]
  have hpl0 := placed_online_iterate before532 suffix532 repairChoiceCode n m 0 T k0 η G true S ω
    s a0 hinv.done_eq hh0
  rw [hP532, hlen532, arithmeticAt_pc_zero_eq 532 s.machine hinv.pc_eq] at hpl0
  let s0 := { s with machine := arithmeticAt 532 ((arithmeticStep repairChoiceCode)^[k0] a0), work := s.work + k0 }
  have hs0_eq : (onlineStep P n m 0 T η G true S ω)^[k0] s = s0 := hpl0
  have hs0_hh : s0.machine.halted = false := hh0
  have hs0_hd : s0.done = false := hinv.done_eq
  have hs0_nr (r : ℕ) (hr : r ≠ 10) : s0.machine.nr r = s.machine.nr r := hnr0 r hr
  have hs0_rr (r : ℕ) (h80 : r ≠ 80) (h81 : r ≠ 81) : s0.machine.rr r = s.machine.rr r := hrr0 r h80 h81
  have hs0_nm : s0.machine.nm = s.machine.nm := hnm0
  have hs0_rm : s0.machine.rm = s.machine.rm := hrm0
  have hs0_inv : SampledGraphInv b G H halves w s0.machine.nm s0.machine.rm := by
    change SampledGraphInv b G H halves w s0.machine.nm s0.machine.rm
    rw [hs0_nm, hs0_rm]
    exact hinv.inv
  have hs0_ro : readOutput s0.machine = ref.H :=
    (sampledGraph_readOutput hs0_inv).trans ((sampledGraph_readOutput hinv.inv).symm.trans hinv.ro_eq)
  cases hcc : counterChoice Δ false ref with
  | some u =>
    rw [hcc] at hbranch
    have hpc541 : s0.machine.pc = 541 := by change 532 + _ = 541; rw [hbranch.1]
    have hget541 : P[541]? = some (.core (.jump 544)) := by
      dsimp only [P]
      rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
        heapInitFront_nil_length]
      simp [sampledLoopTail, repairChoiceCode]
    let sJump : InteractionState := { s0 with machine := { s0.machine with pc := 544 }, work := s0.work + 1 }
    have hsJ : onlineStep P n m 0 T η G true S ω s0 = sJump := by
      simp [P, onlineStep, hs0_hh, hs0_hd, hpc541, hget541, arithmeticStep, sJump]
    have hinv_sJ : SampledLoopCore K n m T η G { sJump with machine := { sJump.machine with pc := 532 } }
        H halves w liveBool ref := by
      dsimp only [sJump]
      refine ⟨rfl, hs0_hh, hinv.done_eq, hs0_inv, hinv.weights, ?_,
        hs0_ro, hinv.live_eq, hinv.live_sub, hinv.liveBool_hi, hinv.liveBool_spec,
        hinv.pending_empty, hinv.stopped_false, hinv.est_nonneg,
        ⟨(hs0_nr 119 (by decide)).trans hinv.dir_le.1,
         (hs0_nr 119 (by decide)).symm ▸ (hs0_nr 151 (by decide)).symm ▸ hinv.dir_le.2⟩,
        fun j hj => by rw [hs0_nr 119 (by decide), hs0_nr 151 (by decide), hs0_nm]; exact hinv.dir_map j hj,
        by rw [hs0_nr 120 (by decide), hs0_nr 151 (by decide)]; exact hinv.table_eq,
        (hs0_nr 0 (by decide)).trans hinv.nr0, (hs0_nr 100 (by decide)).trans hinv.nr100,
        (hs0_nr 111 (by decide)).trans hinv.nr111, (hs0_nr 112 (by decide)).trans hinv.nr112,
        (hs0_nr 113 (by decide)).trans hinv.nr113, (hs0_nr 114 (by decide)).trans hinv.nr114,
        by rw [hs0_nr 117 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr117,
        by rw [hs0_nr 118 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr118,
        by rw [hs0_nr 121 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr121,
        by rw [hs0_nr 122 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr122,
        (hs0_nr 133 (by decide)).trans hinv.nr133, (hs0_nr 134 (by decide)).trans hinv.nr134,
        by rw [hs0_nr 135 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr135,
        by rw [hs0_nr 136 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr136,
        by rw [hs0_nr 137 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr137,
        by rw [hs0_nr 138 (by decide), hs0_nr 137 (by decide)]; exact hinv.nr138,
        by rw [hs0_nr 139 (by decide), hs0_nr 138 (by decide)]; exact hinv.nr139,
        by rw [hs0_nr 140 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr140,
        by rw [hs0_nr 141 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr141,
        by rw [hs0_nr 153 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr153,
        by rw [hs0_nr 156 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr156,
        (hs0_rr 20 (by decide) (by decide)).trans hinv.rr20,
        (hs0_rr 131 (by decide) (by decide)).trans hinv.rr131,
        (hs0_rr 140 (by decide) (by decide)).trans hinv.rr140,
        (hs0_rr 141 (by decide) (by decide)).trans hinv.rr141,
        fun j hj => by rw [hs0_nr 151 (by decide), hs0_nr 153 (by decide), hs0_nm]; exact hinv.table_ptrs j hj,
        fun x hx => by rw [hs0_nr 118 (by decide), hs0_nm]; exact hinv.links_ok x hx,
        fun j hj => by rw [hs0_nr 117 (by decide), hs0_nr 121 (by decide), hs0_nm]; exact hinv.leaves_ok j hj,
        by rw [hs0_nr 153 (by decide), hs0_nm, hs0_rm]; exact hinv.forest_inv,
        by rw [hs0_nr 135 (by decide), hs0_nm, hs0_rm]; exact hinv.counter_heap⟩
      · exact ⟨(hs0_nr 101 (by decide)).trans hinv.bases.hSlotIdx,
          (hs0_nr 102 (by decide)).trans hinv.bases.hhSlot1,
          (hs0_nr 103 (by decide)).trans hinv.bases.hdegH,
          (hs0_nr 104 (by decide)).trans hinv.bases.hheadH,
          (hs0_nr 105 (by decide)).trans hinv.bases.hnextH,
          (hs0_nr 106 (by decide)).trans hinv.bases.hprevH,
          (hs0_nr 107 (by decide)).trans hinv.bases.hedgeId,
          (hs0_nr 108 (by decide)).trans hinv.bases.hedgeU,
          (hs0_nr 109 (by decide)).trans hinv.bases.hedgeV,
          (hs0_nr 110 (by decide)).trans hinv.bases.hhalfIdx⟩
    obtain ⟨k1, hk1, htrace, H', halves', w', est', H_rem, selectedEdges, hrep⟩ :=
      repairSubroutine_correct_with_trace K n m T η G S ω sJump H halves w liveBool ref u
        (degreeViolationScore ref η Δ) hK hg hm hw hη hdense hnp hω rfl hbranch.2
        hinv_sJ (by dsimp only [sJump]; rw [hs0_nr 136 (by decide), hs0_nm, hs0_rm]; exact hinv.degree_heap)
        (fun v _ _ => rfl)
    have hsJ_hist : sJump.history = s.history := rfl
    rw [hsJ_hist] at hk1 hrep
    have hentry : (onlineStep P n m 0 T η G true S ω)^[1+k0] s = sJump := by
      rw [Function.iterate_add_apply,Function.iterate_one,hs0_eq,hsJ]
    have htr := htrace.extend (total := k1+(1+k0)) hentry le_rfl
    rw [hsJ_hist] at htr
    refine ⟨k1 + (1 + k0), by omega, H', halves', w', est', H_rem, selectedEdges, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, hs0_eq, hsJ]
    rcases hrep with ⟨hinv_fin, hwk_fin, hh1_fin, hh2_fin, hlen_fin, hout_fin, hmsg_fin,
      hperm_fin, hrem_fin, hsel_len, hedge, hsel_mem, hest_fin⟩
    exact ⟨hinv_fin, by rw [hwk_fin]; dsimp only [sJump, s0]; omega, hout_fin, hmsg_fin,
      hh1_fin, hh2_fin, hlen_fin, hperm_fin, hrem_fin, withDrawTrace_intro withTrace htr (sampledBatchPost_of_match withEdges hsel_len hedge), hsel_mem, hest_fin⟩
  | none =>
    rw [hcc] at hbranch
    cases hdc : degreeChoice η Δ ref with
    | some u =>
      rw [hdc] at hbranch
      have hpc542 : s0.machine.pc = 542 := by change 532 + _ = 542; rw [hbranch.1]
      have hget542 : P[542]? = some (.core (.jump 544)) := by
        dsimp only [P]
        rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
          heapInitFront_nil_length]
        simp [sampledLoopTail, repairChoiceCode]
      let sJump : InteractionState := { s0 with machine := { s0.machine with pc := 544 }, work := s0.work + 1 }
      have hsJ : onlineStep P n m 0 T η G true S ω s0 = sJump := by
        simp [P, onlineStep, hs0_hh, hs0_hd, hpc542, hget542, arithmeticStep, sJump]
      have hinv_sJ : SampledLoopCore K n m T η G { sJump with machine := { sJump.machine with pc := 532 } }
          H halves w liveBool ref := by
        dsimp only [sJump]
        refine ⟨rfl, hs0_hh, hinv.done_eq, hs0_inv, hinv.weights, ?_,
          hs0_ro, hinv.live_eq, hinv.live_sub, hinv.liveBool_hi, hinv.liveBool_spec,
          hinv.pending_empty, hinv.stopped_false, hinv.est_nonneg,
          ⟨(hs0_nr 119 (by decide)).trans hinv.dir_le.1,
           (hs0_nr 119 (by decide)).symm ▸ (hs0_nr 151 (by decide)).symm ▸ hinv.dir_le.2⟩,
          fun j hj => by rw [hs0_nr 119 (by decide), hs0_nr 151 (by decide), hs0_nm]; exact hinv.dir_map j hj,
          by rw [hs0_nr 120 (by decide), hs0_nr 151 (by decide)]; exact hinv.table_eq,
          (hs0_nr 0 (by decide)).trans hinv.nr0, (hs0_nr 100 (by decide)).trans hinv.nr100,
          (hs0_nr 111 (by decide)).trans hinv.nr111, (hs0_nr 112 (by decide)).trans hinv.nr112,
          (hs0_nr 113 (by decide)).trans hinv.nr113, (hs0_nr 114 (by decide)).trans hinv.nr114,
          by rw [hs0_nr 117 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr117,
          by rw [hs0_nr 118 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr118,
          by rw [hs0_nr 121 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr121,
          by rw [hs0_nr 122 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr122,
          (hs0_nr 133 (by decide)).trans hinv.nr133, (hs0_nr 134 (by decide)).trans hinv.nr134,
          by rw [hs0_nr 135 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr135,
          by rw [hs0_nr 136 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr136,
          by rw [hs0_nr 137 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr137,
          by rw [hs0_nr 138 (by decide), hs0_nr 137 (by decide)]; exact hinv.nr138,
          by rw [hs0_nr 139 (by decide), hs0_nr 138 (by decide)]; exact hinv.nr139,
          by rw [hs0_nr 140 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr140,
          by rw [hs0_nr 141 (by decide), hs0_nr 136 (by decide)]; exact hinv.nr141,
          by rw [hs0_nr 153 (by decide), hs0_nr 151 (by decide)]; exact hinv.nr153,
          by rw [hs0_nr 156 (by decide), hs0_nr 135 (by decide)]; exact hinv.nr156,
          (hs0_rr 20 (by decide) (by decide)).trans hinv.rr20,
          (hs0_rr 131 (by decide) (by decide)).trans hinv.rr131,
          (hs0_rr 140 (by decide) (by decide)).trans hinv.rr140,
          (hs0_rr 141 (by decide) (by decide)).trans hinv.rr141,
          fun j hj => by rw [hs0_nr 151 (by decide), hs0_nr 153 (by decide), hs0_nm]; exact hinv.table_ptrs j hj,
          fun x hx => by rw [hs0_nr 118 (by decide), hs0_nm]; exact hinv.links_ok x hx,
          fun j hj => by rw [hs0_nr 117 (by decide), hs0_nr 121 (by decide), hs0_nm]; exact hinv.leaves_ok j hj,
          by rw [hs0_nr 153 (by decide), hs0_nm, hs0_rm]; exact hinv.forest_inv,
          by rw [hs0_nr 135 (by decide), hs0_nm, hs0_rm]; exact hinv.counter_heap⟩
        · exact ⟨(hs0_nr 101 (by decide)).trans hinv.bases.hSlotIdx,
            (hs0_nr 102 (by decide)).trans hinv.bases.hhSlot1,
            (hs0_nr 103 (by decide)).trans hinv.bases.hdegH,
            (hs0_nr 104 (by decide)).trans hinv.bases.hheadH,
            (hs0_nr 105 (by decide)).trans hinv.bases.hnextH,
            (hs0_nr 106 (by decide)).trans hinv.bases.hprevH,
            (hs0_nr 107 (by decide)).trans hinv.bases.hedgeId,
            (hs0_nr 108 (by decide)).trans hinv.bases.hedgeU,
            (hs0_nr 109 (by decide)).trans hinv.bases.hedgeV,
            (hs0_nr 110 (by decide)).trans hinv.bases.hhalfIdx⟩
      obtain ⟨k1, hk1, htrace, H', halves', w', est', H_rem, selectedEdges, hrep⟩ :=
        repairSubroutine_correct_with_trace K n m T η G S ω sJump H halves w liveBool ref u
          (degreeViolationScore ref η Δ) hK hg hm hw hη hdense hnp hω rfl hbranch.2
          hinv_sJ (by dsimp only [sJump]; rw [hs0_nr 136 (by decide), hs0_nm, hs0_rm]; exact hinv.degree_heap)
          (fun v _ _ => rfl)
      have hsJ_hist : sJump.history = s.history := rfl
      rw [hsJ_hist] at hk1 hrep
      have hentry : (onlineStep P n m 0 T η G true S ω)^[1+k0] s = sJump := by
        rw [Function.iterate_add_apply,Function.iterate_one,hs0_eq,hsJ]
      have htr := htrace.extend (total := k1+(1+k0)) hentry le_rfl
      rw [hsJ_hist] at htr
      refine ⟨k1 + (1 + k0), by omega, H', halves', w', est', H_rem, selectedEdges, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, hs0_eq, hsJ]
      rcases hrep with ⟨hinv_fin, hwk_fin, hh1_fin, hh2_fin, hlen_fin, hout_fin, hmsg_fin,
        hperm_fin, hrem_fin, hsel_len, hedge, hsel_mem, hest_fin⟩
      exact ⟨hinv_fin, by rw [hwk_fin]; dsimp only [sJump, s0]; omega, hout_fin, hmsg_fin,
        hh1_fin, hh2_fin, hlen_fin, hperm_fin, hrem_fin, withDrawTrace_intro withTrace htr (sampledBatchPost_of_match withEdges hsel_len hedge), hsel_mem, hest_fin⟩
    | none =>
      rw [hdc] at hbranch
      have hpc543 : s0.machine.pc = 543 := by change 532 + _ = 543; rw [hbranch]
      have hget543 : P[543]? = some (.core (.jump 1270)) := by
        dsimp only [P]
        rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
          heapInitFront_nil_length]
        simp [sampledLoopTail, repairChoiceCode]
      let sY : InteractionState := { s0 with machine := { s0.machine with pc := 1270 }, work := s0.work + 1 }
      have hsY_eq : onlineStep P n m 0 T η G true S ω s0 = sY := by
        simp [P, onlineStep, hs0_hh, hs0_hd, hpc543, hget543, arithmeticStep, sY]
      have hyield_get : P[1270]? = some .yield := by
        dsimp only [P]
        rw [sampledRefreshProgram_split_tail, List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
          heapInitFront_nil_length]
        have hrlen : repairSubroutine.length = 726 := repairSubroutine_length
        simp [sampledLoopTail, repairChoiceCode, hrlen, yieldSubroutine]
      have hro_Y : readOutput sY.machine = ref.H := by
        dsimp only [sY]
        exact hs0_ro
      have hnext_eq : onlineStep P n m 0 T η G true S ω sY =
          (let H_out := readOutput sY.machine
           let outs := sY.outputs ++ [⟨sY.G, H_out, sY.work + 1⟩]
           let hist : History :=
             (sY.history.1 ++ [sY.work + 1, H_out.length] ++ H_out.flatMap (fun e => [e.id, e.u, e.v]),
              sY.history.2.1 ++ H_out.map Edge.weight, sY.history.2.2)
           if T + 1 ≤ outs.length then
             { sY with machine := { sY.machine with pc := 1271 }, history := hist, outputs := outs, work := sY.work + 1, done := true }
           else match deliver n m 0 true sY.G (S hist) with
           | none => { sY with machine := { sY.machine with pc := 1271 }, history := hist, outputs := outs, work := sY.work + 1, done := true }
           | some G' => { sY with machine := { sY.machine with pc := 1271 }, G := G', message := S hist, outputs := outs, work := sY.work + 1, history := (hist.1 ++ (S hist).1, hist.2.1 ++ (S hist).2, hist.2.2) }) := by
        have hsY_hh : sY.machine.halted = false := hh0
        have hsY_hd : sY.done = false := hinv.done_eq
        have hsY_pc : sY.machine.pc = 1270 := rfl
        unfold onlineStep
        dsimp only
        rw [if_neg (by simp [hsY_hd, hsY_hh]), hsY_pc, hyield_get]
        rfl
      let snap : Snapshot := ⟨sY.G, readOutput sY.machine, sY.work + 1⟩
      have hyG : sY.G = ref.live := hinv.live_eq
      have hys : sY.outputs = s.outputs := rfl
      have hnext := hnext_eq
      dsimp only at hnext
      change onlineStep P n m 0 T η G true S ω sY =
        (if T + 1 ≤ (sY.outputs ++ [snap]).length then _
         else match deliver n m 0 true sY.G (S (queryPacket sY)) with
         | none => _
         | some _ => _) at hnext
      refine ⟨1 + k0, by omega, ?_⟩
      have hsY_it : (onlineStep P n m 0 T η G true S ω)^[1 + k0] s = sY := by
        rw [Function.iterate_add_apply, Function.iterate_one, hs0_eq, hsY_eq]
      rw [hsY_it]
      refine ⟨by simp [sY, s0]; omega, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · rw [hnext]
        split
        · change sY.outputs ++ [snap] = _
          simp only [hys, snap, hyG, hro_Y]
        · split <;> change sY.outputs ++ [snap] = _ <;> simp only [hys, snap, hyG, hro_Y]
      · split_ifs with hstop
        · rw [hnext]
          split
          · rfl
          · rename_i ht
            have htime : ¬ T ≤ ref.deletions := by simpa [hys, houts] using ht
            rw [hyG, hstop.resolve_left htime]
        · push Not at hstop
          obtain ⟨hT_gt, hdel_ne⟩ := hstop
          obtain ⟨G', hdel⟩ := Option.ne_none_iff_exists'.mp hdel_ne
          have hdel_sY : deliver n m 0 true sY.G (S (queryPacket sY)) = some G' := by
            simpa [sY, s0, hinv.live_eq] using hdel
          have hmsg_shape : ∃ id, S (queryPacket sY) = ([1, id], []) ∧
              (∃ e ∈ ref.live, e.id = id) ∧ G' = ref.live.filter (fun x => decide (x.id ≠ id)) := by
            exact deliver_dec_some hdel
          obtain ⟨id, hS_eq, ⟨e, he_mem, hid⟩, rfl⟩ := hmsg_shape
          have he_sub := (filter_getD_sublist G liveBool).subset (hinv.live_sub ▸ he_mem)
          have hvg_e := hg.2 e he_sub
          have he_live : e ∈ ((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) :=
            hinv.live_sub ▸ he_mem
          rw [List.mem_map] at he_live
          obtain ⟨idx, hidx_mem, hidx_eq⟩ := he_live
          obtain ⟨hidx_range, hidx_live⟩ := List.mem_filter.mp hidx_mem
          have hidx_lt : idx < G.length := List.mem_range.mp hidx_range
          have hG_idx : G[idx] = e := by simpa [List.getD_eq_getElem?_getD, hidx_lt] using hidx_eq
          refine ⟨id, idx, e, hvg_e.1, hS_eq, he_mem, hid, hidx_lt, hG_idx, hidx_live, ?_⟩
          let next := onlineStep P n m 0 T η G true S ω sY
          have hnext_run : next = { sY with
              machine := { sY.machine with pc := 1271 }
              G := ref.live.filter (fun x => decide (x.id ≠ id))
              message := ([1, id], [])
              outputs := sY.outputs ++ [⟨ref.live, ref.H, sY.work + 1⟩]
              work := sY.work + 1
              history := ((queryPacket sY).1 ++ [1, id], (queryPacket sY).2.1, (queryPacket sY).2.2) } := by
            rw [show next = onlineStep P n m 0 T η G true S ω sY from rfl, hnext, if_neg (by simpa [hys, houts] using hT_gt), hdel_sY]
            change { sY with machine := { sY.machine with pc := 1271 }, G := _, message := S (queryPacket sY), outputs := sY.outputs ++ [snap], work := sY.work + 1, history := ((queryPacket sY).1 ++ (S (queryPacket sY)).1, (queryPacket sY).2.1 ++ (S (queryPacket sY)).2, (queryPacket sY).2.2) } = _
            simp only [hS_eq, snap, hyG, hro_Y, List.append_nil]
          -- Phase Y1: onlineDeletion (1271 -> 1305)
          let table := s.machine.nr 151
          let leaf := table + n
          let dense := leaf + stride
          let links := dense + m
          let arena := links + stride
          let counterHeapBase := arena + n * stride
          let degreeHeapBase := counterHeapBase + stride
          let bu := vertexTreeBase arena d e.u
          let bv := vertexTreeBase arena d e.v
          let luv := width + idx
          let pu := heapUpdatePath luv
          have hluv_lo : width ≤ luv := by dsimp [luv]; omega
          have hluv_hi : luv < width * 2 := by dsimp [luv]; omega
          have hpu_ne : pu ≠ [] := List.ne_nil_of_mem (heapUpdatePath_head ((Nat.two_pow_pos d).trans_le hluv_lo))
          have hpu_nd : pu.Nodup := heapUpdatePath_nodup luv
          have hArena : s.machine.nr 153 = arena := hinv.nr153
          have hDis := canonicalSampledBases_disjoint n m
          obtain ⟨h119_eq, h119_le⟩ := hinv.dir_le
          have hdisj : DisjointSampledBases b := hDis
          have hactive (v : ℕ) (hv : e.u = v ∨ e.v = v) :
              incidentForestMask G d liveBool v luv = true := by
            simp [incidentForestMask, luv, width, hidx_lt, hidx_live, List.getD_eq_getElem?_getD, hG_idx, hv]
          have hparents (v : ℕ) (hv : v < n) (he : e.u = v ∨ e.v = v)
              (x : ℕ) (hx : x ∈ pu) :
              next.machine.nm (vertexTreeBase arena d v + x) = x / 2 := by
            rw [hnext_run]
            change s0.machine.nm _ = _
            rw [hs0_nm, ← hArena]
            exact hinv.forest_inv.parents v hv luv hluv_lo hluv_hi (hactive v he) x hx
          have hparU := hparents e.u hvg_e.1 (Or.inl rfl)
          have hparV := hparents e.v hvg_e.2.1 (Or.inr rfl)
          have hpu_chainU := heapUpdatePath_chain next.machine.nm bu luv hparU
          have hpu_chainV := heapUpdatePath_chain next.machine.nm bv luv hparV
          have hmark (v : ℕ) (hv : e.u = v ∨ e.v = v) :
              MarksActiveAncestors (incidentForestMask G d liveBool v) luv pu d 1 :=
            heapUpdatePath_marks _ luv d 1 1 (hactive v hv)
              (by decide) le_rfl (by decide) (by simpa using hluv_lo) (by simpa using hluv_hi)
          have hmarkU := hmark e.u (Or.inl rfl)
          have hmarkV := hmark e.v (Or.inr rfl)
          let aY : InteractionState := { next with machine := { next.machine with pc := 0 } }
          have haY_nm : aY.machine.nm = s.machine.nm := by change next.machine.nm = _; rw [hnext_run]; exact hs0_nm
          have haY_rm : aY.machine.rm = s.machine.rm := by change next.machine.rm = _; rw [hnext_run]; exact hs0_rm
          have haY_nr (r : ℕ) (h10n : r ≠ 10) : aY.machine.nr r = s.machine.nr r := by
            change next.machine.nr r = _
            rw [hnext_run]; exact hs0_nr r h10n
          have hbu : vertexTreeBase (s.machine.nr 153) d e.u = bu := by rw [hArena]
          have hbv : vertexTreeBase (s.machine.nr 153) d e.v = bv := by rw [hArena]
          let kd := 6 * (pu.length + pu.length) + 22
          have hdel_ok := onlineDeletion_full [] n m T η G S ω aY id idx e.u e.v bu bv luv luv d d
            pu pu (incidentForestMask G d liveBool e.u) (incidentForestMask G d liveBool e.v)
            rfl (by change next.machine.halted = false; rw [hnext_run]; exact hh0) (by change next.done = false; rw [hnext_run]; exact hinv.done_eq)
            ((haY_nr 0 (by decide)).trans hinv.nr0) (by change next.message = _; rw [hnext_run])
            (by rw [haY_nr 119 (by decide), haY_nm, ← hid, ← hG_idx]; exact (hinv.dir_map idx hidx_lt).1)
            (by rw [haY_nr 108 (by decide), haY_nm, hinv.bases.hedgeU, ← hG_idx]; exact (hinv.inv.edge_tables idx hidx_lt).2.1)
            (by rw [haY_nr 109 (by decide), haY_nm, hinv.bases.hedgeV, ← hG_idx]; exact (hinv.inv.edge_tables idx hidx_lt).2.2.1)
            (by rw [haY_nr 120 (by decide), haY_nm, hinv.table_eq, ← hbu]; exact hinv.table_ptrs e.u hvg_e.1)
            (by rw [haY_nr 120 (by decide), haY_nm, hinv.table_eq, ← hbv]; exact hinv.table_ptrs e.v hvg_e.2.1)
            (by rw [haY_nr 121 (by decide), haY_nm]; exact (hinv.leaves_ok idx hidx_lt).2)
            (by rw [haY_nr 122 (by decide), haY_nm, hinv.nr122, ← hinv.nr121]; exact (hinv.leaves_ok idx hidx_lt).2)
            hpu_ne hpu_ne hpu_nd hpu_nd hpu_chainU hpu_chainV
            hparU hparV
            (by rw [haY_rm, ← hbu]; exact hinv.forest_inv.tree e.u hvg_e.1)
            (by rw [haY_rm, ← hbv]; exact hinv.forest_inv.tree e.v hvg_e.2.1)
            hmarkU hmarkV
            (fun x hx y _ => vertexTreeBase_separate hvg_e.2.2.1 hx ((heapUpdatePath_le (by assumption)).trans_lt hluv_hi))
            (fun x hx y _ => vertexTreeBase_separate hvg_e.2.2.1.symm hx ((heapUpdatePath_le (by assumption)).trans_lt hluv_hi))
          obtain ⟨hkd, pc_d, hh_d, hd_d, nm_d, wk_d, hist_d, G_d, msg_d, out_d,
            htU_d, htV_d, rm_d, d_0, d_10, d_11, d_100, d_rr⟩ := hdel_ok
          have hkd_bd : kd ≤ 6 * (2 * (d + 1)) + 22 := by
            have hll : luv.log2 ≤ d := by
              rw [Nat.log2_eq_log_two]
              have : luv < 2 ^ (d + 1) := by simpa [pow_succ, width] using hluv_hi
              exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by dsimp [luv]; omega)).mpr this)
            omega
          let before1271 : OnlineProgram :=
            heapInitFront K [] ++ repairChoiceCode.map (OnlineInstruction.core ∘ relocateArithmetic 532) ++
            [.core (.jump 544), .core (.jump 544), .core (.jump 1270)] ++ repairSubroutine ++ [.yield]
          let suffix1271 : OnlineProgram :=
            [.core (.natAdd 150 10 0), .core (.natAdd 21 11 0)] ++
            degreeVertexUpdateCode.map (OnlineInstruction.core ∘ relocateArithmetic 1307) ++
            [.core (.natAdd 10 150 0), .core (.jump 544)]
          have hlen1271 : before1271.length = 1271 := by
            simp [before1271, heapInitFront_nil_length, repairChoiceCode, repairSubroutine_length]
          have hP1271 : before1271 ++ (onlineDeletion []).map (OnlinePlacement.relocateOnline 1271) ++ suffix1271 = P := by
            simp [before1271, suffix1271, P, sampledRefreshProgram_split_tail, sampledLoopTail,
              yieldSubroutine, List.append_assoc]
          have hpl_d := OnlinePlacement.iterate_of_running before1271 (onlineDeletion []) suffix1271
            n m 0 T kd η G true S ω aY hh_d
          dsimp only at hpl_d
          rw [hlen1271, hP1271] at hpl_d
          have hst_d : { aY with machine := arithmeticAt 1271 aY.machine } = next := by
            simp [aY, next, hnext_run, arithmeticAt]
          rw [hst_d] at hpl_d
          let tD := { (onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY with
            machine := arithmeticAt 1271 ((onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY).machine }
          have htD_step : (onlineStep P n m 0 T η G true S ω)^[kd] next = tD := hpl_d
          have htD_pc : tD.machine.pc = 1305 := by change 1271 + _ = 1305; rw [pc_d]
          -- Phase Y2: [natAdd 150 10 0, natAdd 21 11 0] (1305 -> 1307), degreeVertexUpdateCode (1307 -> 1369),
          -- [natAdd 10 150 0, jump 544] (1369 -> 544)
          have htD_nm : tD.machine.nm = s.machine.nm := nm_d.trans haY_nm
          have htD_hh : tD.machine.halted = false := hh_d
          have htD_hd : tD.done = false := hd_d
          have htD_0 : tD.machine.nr 0 = 0 := d_0
          have htD_10 : tD.machine.nr 10 = e.u := d_10
          have htD_11 : tD.machine.nr 11 = e.v := d_11
          have htD_rr (r : ℕ) (h70 : r ≠ 70) (h71 : r ≠ 71) (h80 : r ≠ 80) (h81 : r ≠ 81) :
              tD.machine.rr r = s.machine.rr r := by
            change ((onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY).machine.rr r = _
            rw [d_rr r h70 h71]
            change next.machine.rr r = _
            rw [hnext_run]
            exact hs0_rr r h80 h81
          have htD_frame (addr : ℕ) (hU : ∀ y ∈ pu, addr ≠ bu + y)
              (hV : ∀ y ∈ pu, addr ≠ bv + y) : tD.machine.rm addr = s.machine.rm addr :=
            (rm_d addr hU hV).trans (congrFun haY_rm addr)
          let liveBool' := Function.update liveBool idx false
          let live' := ref.live.filter (fun x => decide (x.id ≠ id))
          have hlive'_sub_eq : live' = ((List.range G.length).filter liveBool').map (fun j => G.getD j ⟨0, 0, 0, 0⟩) := by
            dsimp only [live', liveBool']
            rw [filter_liveBool_erase G liveBool idx id hg.1 hidx_lt (by simp [hG_idx, hid]), hinv.live_sub]
          have hforest : IncidentForestInv n arena d (incidentForestMask G d liveBool) s.machine.nm s.machine.rm := hArena ▸ hinv.forest_inv
          have htD_forest : IncidentForestInv n arena d (incidentForestMask G d liveBool') tD.machine.nm tD.machine.rm := by
            rw [htD_nm]
            apply hforest.after_delete_edge hidx_lt (by simpa only [hG_idx] using hvg_e.2.2.1) (hidx_lt.trans_le hcap_G)
            · rw [hG_idx]; exact htU_d
            · rw [hG_idx]; exact htV_d
            · simpa only [hG_idx] using htD_frame
          have h135 : s.machine.nr 135 = counterHeapBase := hinv.nr135
          have h136 : s.machine.nr 136 = degreeHeapBase := hinv.nr136.trans (by rw [h135])
          have h118 : s.machine.nr 118 = links := hinv.nr118
          have hEnd (v : ℕ) (hv : v < n) : vertexTreeBase arena d v + 2^(d+1) ≤ counterHeapBase :=
            vertexTreeBase_end_le arena d n v hv
          have hsep (v : ℕ) (hv : v < n) (addr : ℕ) (ha : counterHeapBase ≤ addr) (y : ℕ) (hy : y ∈ pu) :
              addr ≠ vertexTreeBase arena d v + y := by
            have hb := hEnd v hv
            have hy' : y < 2^(d+1) := (heapUpdatePath_le hy).trans_lt (by simpa [width, pow_succ] using hluv_hi)
            omega
          -- Execute [natAdd 150 10 0, natAdd 21 11 0] (2 steps)
          let before1305 : OnlineProgram := before1271 ++ (onlineDeletion []).map (OnlinePlacement.relocateOnline 1271)
          have hlen1305 : before1305.length = 1305 := by
            have hod : (onlineDeletion []).length = 34 := by
              simp [onlineDeletion, placedOnlineBlock, deletionLookup, deleteEndpointPaths, rankUpdateKernel]
            simp [before1305, hlen1271, hod]
          have hP1305 : P = before1305 ++ [.core (.natAdd 150 10 0), .core (.natAdd 21 11 0)] ++
              (degreeVertexUpdateCode.map (OnlineInstruction.core ∘ relocateArithmetic 1307) ++
                [.core (.natAdd 10 150 0), .core (.jump 544)]) := by
            simpa only [before1305, suffix1271, List.append_assoc] using hP1271.symm
          have hg1305 : P[1305]? = some (.core (.natAdd 150 10 0)) := by
            rw [hP1305, List.append_assoc, List.getElem?_append_right (by omega), hlen1305]; simp
          have hg1306 : P[1306]? = some (.core (.natAdd 21 11 0)) := by
            rw [hP1305, List.append_assoc, List.getElem?_append_right (by omega), hlen1305]; simp
          let tD1 : InteractionState :=
            { tD with machine := { tD.machine with pc := 1307, nr := Function.update (Function.update tD.machine.nr 150 e.u) 21 e.v }, work := tD.work + 2 }
          have htD1_step : (onlineStep P n m 0 T η G true S ω)^[2] tD = tD1 := by
            simp [Function.iterate_succ_apply', onlineStep, htD_hh, htD_hd, htD_pc, hg1305, hg1306,
              arithmeticStep, htD_0, htD_10, htD_11, tD1]
          -- Run degreeVertexUpdateCode (1307 -> 1369)
          let aD1 : ArithmeticState := { tD1.machine with pc := 0 }
          let vFin : Fin n := ⟨e.v, hvg_e.2.1⟩
          let degG_v := degree n live' vFin
          let degH_v := degree n ref.H vFin
          have haD1_nr (r : ℕ) (h150 : r ≠ 150) (h21 : r ≠ 21) : aD1.nr r = tD.machine.nr r := by
            change (Function.update (Function.update tD.machine.nr 150 e.u) 21 e.v) r = _
            simp [h150, h21]
          have haD1_100 (r : ℕ) (hr : 100 ≤ r) (h150 : r ≠ 150) : aD1.nr r = s.machine.nr r := by
            rw [haD1_nr r h150 (by omega)]
            exact (d_100 r hr).trans (haY_nr r (by omega))
          have haD1_nm : aD1.nm = s.machine.nm := by exact htD_nm
          have haD1_degG : aD1.rm (aD1.nm (table + vFin.val) + 1) = degG_v := by
            rw [haD1_nm, hinv.table_ptrs vFin.val vFin.isLt, hArena]
            exact activeLeaves_live_degree n d G live' liveBool' aD1.rm (vertexTreeBase arena d vFin.val)
              hg hw hcap_G hlive'_sub_eq (hlive'_sub_eq ▸ filter_getD_sublist G liveBool') vFin
              (htD_forest.tree vFin.val vFin.isLt)
          have haD1_count : aD1.nm (b.degHBase + vFin.val) < 2 ^ (d + 1) ∧
              (aD1.nm (b.degHBase + vFin.val) : ℝ) * p⁻¹ = degH_v := by
            rw [haD1_nm, hinv.inv.deg_eq vFin.val vFin.isLt]
            have hbd := halves_length_lt_pow hinv.inv vFin
            refine ⟨by change (halves vFin.val).length ≤ 2 * m at hbd; rw [pow_succ']; change m < 2^d at hcap_m; omega, ?_⟩
            rw [← hinv.inv.deg_eq vFin.val vFin.isLt,
              ← packed_sampled_degree b G H halves w s.machine vFin p⁻¹ hinv.inv hinv.weights, hinv.ro_eq]
            rfl
          have haD1_heap : MaxHeapInv n width degreeHeapBase (degreeViolationScore ref η Δ) aD1.nm aD1.rm := by
            rw [haD1_nm]
            intro j hj
            have ha : counterHeapBase ≤ degreeHeapBase + j := by dsimp [degreeHeapBase]; omega
            change tD.machine.rm _ = _ ∧ s.machine.nm _ = _
            rw [htD_frame _ (hsep _ hvg_e.1 _ ha) (hsep _ hvg_e.2.1 _ ha), ← h136]
            exact hinv.degree_heap j hj
          have hd_v := degreeVertexUpdateCode_correct aD1 d b.degHBase links table degreeHeapBase p⁻¹ (η * Δ / 2)
            degH_v degG_v vFin (degreeViolationScore ref η Δ) rfl hh_d hle_n
            ((haD1_nr 0 (by decide) (by decide)).trans d_0)
            (by simp [aD1, tD1, vFin])
            ((haD1_100 103 (by decide) (by decide)).trans hinv.bases.hdegH)
            ((haD1_100 113 (by decide) (by decide)).trans hinv.nr113)
            ((haD1_100 114 (by decide) (by decide)).trans hinv.nr114)
            ((haD1_100 118 (by decide) (by decide)).trans h118)
            ((haD1_100 120 (by decide) (by decide)).trans hinv.table_eq)
            ((haD1_100 133 (by decide) (by decide)).trans hinv.nr133)
            ((haD1_100 136 (by decide) (by decide)).trans h136)
            ((htD_rr 20 (by decide) (by decide) (by decide) (by decide)).trans hinv.rr20)
            ((htD_rr 141 (by decide) (by decide) (by decide) (by decide)).trans hinv.rr141)
            haD1_count haD1_degG
            (fun x hx => by rw [haD1_nm, ← h118]; exact hinv.links_ok x hx)
            (by dsimp [degreeHeapBase, counterHeapBase, arena, stride, width]; omega)
            haD1_heap
          obtain ⟨kv, hkv, pcv, hhv, hheap_v, nrv, rrv, hframe_v⟩ := hd_v
          let before1307 := before1305 ++ [.core (.natAdd 150 10 0), .core (.natAdd 21 11 0)]
          let suffix1307 : OnlineProgram := [.core (.natAdd 10 150 0), .core (.jump 544)]
          have hlen1307 : before1307.length = 1307 := by simp [before1307, hlen1305]
          have hP1307 : placedOnlineBlock before1307 degreeVertexUpdateCode suffix1307 = P := by
            rw [hP1305]; simp [placedOnlineBlock, before1307, suffix1307, hlen1305, List.append_assoc]
          have hpl_v := placed_online_iterate before1307 suffix1307 degreeVertexUpdateCode n m 0 T kv η G true S ω tD1 aD1 hd_d hhv
          rw [hP1307, hlen1307, arithmeticAt_pc_zero_eq 1307 tD1.machine rfl] at hpl_v
          let mV := (arithmeticStep degreeVertexUpdateCode)^[kv] aD1
          let tV : InteractionState := { tD1 with machine := arithmeticAt 1307 mV, work := tD1.work + kv }
          have htV_step : (onlineStep P n m 0 T η G true S ω)^[kv] tD1 = tV := hpl_v
          have htV_pc : tV.machine.pc = 1369 := by change 1307 + mV.pc = 1369; rw [pcv]
          -- Final 2 steps: [natAdd 10 150 0, jump 544]
          have h163 : P = (before1307 ++ degreeVertexUpdateCode.map
              (OnlineInstruction.core ∘ relocateArithmetic 1307)) ++ suffix1307 := by
            simpa only [placedOnlineBlock, hlen1307, List.append_assoc] using hP1307.symm
          have hlast : (before1307 ++ degreeVertexUpdateCode.map
              (OnlineInstruction.core ∘ relocateArithmetic 1307)).length = 1369 := by
            simp [hlen1307, degreeVertexUpdateCode_length]
          have hg1369 : P[1369]? = some (.core (.natAdd 10 150 0)) := by
            rw [h163, List.getElem?_append_right (by omega), hlast]; rfl
          have hg1370 : P[1370]? = some (.core (.jump 544)) := by
            rw [h163, List.getElem?_append_right (by omega), hlast]; rfl
          have htV_hh : tV.machine.halted = false := hhv
          have htV_hd : tV.done = false := hd_d
          have htV_0 : tV.machine.nr 0 = 0 := (nrv 0 (Or.inl (by decide)) (by decide)).trans ((haD1_nr 0 (by decide) (by decide)).trans d_0)
          have htV_150 : tV.machine.nr 150 = e.u := (nrv 150 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans (by simp [aD1, tD1])
          let sR : InteractionState :=
            { tV with machine := { tV.machine with pc := 544, nr := Function.update tV.machine.nr 10 e.u }, work := tV.work + 2 }
          have hsR_step : (onlineStep P n m 0 T η G true S ω)^[2] tV = sR := by
            simp [Function.iterate_succ_apply', onlineStep, htV_hh, htV_hd, htV_pc, hg1369, hg1370,
              arithmeticStep, htV_0, htV_150, sR]
          -- Build `SampledLoopInv` at `sR` (at PC 532) for `ref_mid` and call `repairSubroutine_correct`
          let uFin : Fin n := ⟨e.u, hvg_e.1⟩
          let ref_mid := { ref with live := live', deletions := ref.deletions + 1 }
          let score_mid := Function.update (degreeViolationScore ref η Δ) vFin
            (if η * Δ / 2 < |degH_v - degG_v| then (1 : ℝ) else 0)
          have hsR_nr100 (r : ℕ) (hr : 100 ≤ r) (h150 : r ≠ 150) : sR.machine.nr r = s.machine.nr r := by
            change (Function.update tV.machine.nr 10 e.u) r = s.machine.nr r
            rw [Function.update_of_ne (by omega)]
            exact (nrv r (Or.inr ⟨by omega, Or.inr (by omega)⟩) (by omega)).trans (haD1_100 r hr h150)
          have hsR_rr (r : ℕ) (h60 : r ≠ 60) (h61 : r ≠ 61) (h62 : r ≠ 62) (h63 : r ≠ 63)
              (h64 : r ≠ 64) (h70 : r ≠ 70) (h71 : r ≠ 71) (h80 : r ≠ 80) (h81 : r ≠ 81) :
              sR.machine.rr r = s.machine.rr r := by
            exact (rrv r h60 h61 h62 h63 h64 h80 h81).trans (htD_rr r h70 h71 h80 h81)
          have hsR_nm_below (addr : ℕ) (ha : addr < degreeHeapBase) : sR.machine.nm addr = s.machine.nm addr := by
            change mV.nm addr = s.machine.nm addr
            rw [(hframe_v addr (Or.inl ha)).1, haD1_nm]
          change s.machine.nr 119 = b.halfEdgeIdxBase + 2*m+n+1 at h119_eq
          change s.machine.nr 119 ≤ table at h119_le
          have hTab : b.halfEdgeIdxBase + (2*m+1) ≤ table := by omega
          have hmTab : m ≤ table := by omega
          have htArena : table ≤ arena := by dsimp [arena, links, dense, leaf]; omega
          have haCounter : arena ≤ counterHeapBase := Nat.le_add_right _ _
          have hcDeg : counterHeapBase ≤ degreeHeapBase := Nat.le_add_right _ _
          have hsR_inv : SampledGraphInv b G H halves w sR.machine.nm sR.machine.rm := by
            apply sampledGraphInv_congr_below hdisj hinv.inv
            · intro addr ha
              change addr < b.halfEdgeIdxBase + (2*m+1) at ha
              exact hsR_nm_below addr (ha.trans_le (hTab.trans (htArena.trans (haCounter.trans hcDeg))))
            · intro addr ha
              change addr < m at ha
              have hlt := ha.trans_le (hmTab.trans htArena)
              change mV.rm addr = _
              rw [(hframe_v addr (Or.inl (hlt.trans_le (haCounter.trans hcDeg)))).2]
              exact htD_frame addr (fun y _ => by dsimp [bu, vertexTreeBase]; omega)
                (fun y _ => by dsimp [bv, vertexTreeBase]; omega)
          have hsR_ro : readOutput sR.machine = ref.H := by
            rw [sampledGraph_readOutput hsR_inv, ← sampledGraph_readOutput hinv.inv, hinv.ro_eq]
          have hinv_sR : SampledLoopCore K n m T η G { sR with machine := { sR.machine with pc := 532 } }
              H halves w liveBool' ref_mid := by
            refine ⟨rfl, hhv, hd_d, hsR_inv, hinv.weights, ?_, hsR_ro, ?_, hlive'_sub_eq, ?_, ?_,
              hinv.pending_empty, hinv.stopped_false, hinv.est_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact ⟨(hsR_nr100 101 (by decide) (by decide)).trans hinv.bases.hSlotIdx,
                (hsR_nr100 102 (by decide) (by decide)).trans hinv.bases.hhSlot1,
                (hsR_nr100 103 (by decide) (by decide)).trans hinv.bases.hdegH,
                (hsR_nr100 104 (by decide) (by decide)).trans hinv.bases.hheadH,
                (hsR_nr100 105 (by decide) (by decide)).trans hinv.bases.hnextH,
                (hsR_nr100 106 (by decide) (by decide)).trans hinv.bases.hprevH,
                (hsR_nr100 107 (by decide) (by decide)).trans hinv.bases.hedgeId,
                (hsR_nr100 108 (by decide) (by decide)).trans hinv.bases.hedgeU,
                (hsR_nr100 109 (by decide) (by decide)).trans hinv.bases.hedgeV,
                (hsR_nr100 110 (by decide) (by decide)).trans hinv.bases.hhalfIdx⟩
            · have hgD : tD.G = next.G := G_d
              change tD.G = live'
              rw [hgD, hnext_run]
            · intro j hj
              change Function.update liveBool idx false j = false
              rw [Function.update_of_ne (by omega)]
              exact hinv.liveBool_hi j hj
            · intro j hj
              change Function.update liveBool idx false j = true ↔ G[j] ∈ ref.live.filter _
              by_cases hji : j = idx
              · subst j
                simp [hG_idx, hid]
              · rw [Function.update_of_ne hji, hinv.liveBool_spec j hj, List.mem_filter]
                simp only [decide_eq_true_eq]
                have hne : G[j].id ≠ id := by
                  intro heq
                  apply hji
                  apply (List.Nodup.getElem_inj_iff (i := j) (j := idx) hg.1 (hi := by simpa using hj) (hj := by simpa using hidx_lt)).mp
                  simpa [hG_idx, hid] using heq
                simp [hne]
            · constructor
              · exact (hsR_nr100 119 (by decide) (by decide)).trans hinv.dir_le.1
              · rw [hsR_nr100 119 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]
                exact hinv.dir_le.2
            · intro j hj
              rw [hsR_nr100 119 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide),
                  hsR_nm_below _ (by have := (hinv.dir_map j hj).2; dsimp [degreeHeapBase, counterHeapBase, arena, links, dense, leaf, table, stride, width] at this ⊢; omega)]
              exact hinv.dir_map j hj
            · rw [hsR_nr100 120 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.table_eq
            · change (Function.update tV.machine.nr 10 e.u) 0 = 0
              rw [Function.update_of_ne (by decide)]; exact htV_0
            · exact (hsR_nr100 100 (by decide) (by decide)).trans hinv.nr100
            · exact (hsR_nr100 111 (by decide) (by decide)).trans hinv.nr111
            · exact (hsR_nr100 112 (by decide) (by decide)).trans hinv.nr112
            · exact (hsR_nr100 113 (by decide) (by decide)).trans hinv.nr113
            · exact (hsR_nr100 114 (by decide) (by decide)).trans hinv.nr114
            · rw [hsR_nr100 117 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr117
            · rw [hsR_nr100 118 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr118
            · rw [hsR_nr100 121 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr121
            · rw [hsR_nr100 122 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr122
            · exact (hsR_nr100 133 (by decide) (by decide)).trans hinv.nr133
            · exact (hsR_nr100 134 (by decide) (by decide)).trans hinv.nr134
            · rw [hsR_nr100 135 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr135
            · rw [hsR_nr100 136 (by decide) (by decide), hsR_nr100 135 (by decide) (by decide)]; exact hinv.nr136
            · rw [hsR_nr100 137 (by decide) (by decide), hsR_nr100 136 (by decide) (by decide)]; exact hinv.nr137
            · rw [hsR_nr100 138 (by decide) (by decide), hsR_nr100 137 (by decide) (by decide)]; exact hinv.nr138
            · rw [hsR_nr100 139 (by decide) (by decide), hsR_nr100 138 (by decide) (by decide)]; exact hinv.nr139
            · rw [hsR_nr100 140 (by decide) (by decide), hsR_nr100 135 (by decide) (by decide)]; exact hinv.nr140
            · rw [hsR_nr100 141 (by decide) (by decide), hsR_nr100 136 (by decide) (by decide)]; exact hinv.nr141
            · rw [hsR_nr100 153 (by decide) (by decide), hsR_nr100 151 (by decide) (by decide)]; exact hinv.nr153
            · rw [hsR_nr100 156 (by decide) (by decide), hsR_nr100 135 (by decide) (by decide)]; exact hinv.nr156
            · exact (hsR_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr20
            · exact (hsR_rr 131 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr131
            · exact (hsR_rr 140 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr140
            · exact (hsR_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinv.rr141
            · intro j hj
              rw [hsR_nr100 151 (by decide) (by decide), hsR_nr100 153 (by decide) (by decide),
                  hsR_nm_below _ (by dsimp [table, degreeHeapBase, counterHeapBase, arena, links, dense, leaf, stride, width]; omega)]
              exact hinv.table_ptrs j hj
            · intro x hx
              rw [hsR_nr100 118 (by decide) (by decide)]
              apply (hsR_nm_below _ ?_).trans (hinv.links_ok x hx)
              rw [h118]
              apply lt_of_lt_of_le _ (haCounter.trans hcDeg)
              change x < width*2 at hx
              dsimp [arena, stride]; omega
            · intro j hj
              rw [hsR_nr100 117 (by decide) (by decide), hsR_nr100 121 (by decide) (by decide)]
              refine ⟨(hsR_nm_below _ ?_).trans (hinv.leaves_ok j hj).1,
                (hsR_nm_below _ ?_).trans (hinv.leaves_ok j hj).2⟩
              · apply lt_of_lt_of_le _ (haCounter.trans hcDeg)
                change s.machine.nr 117 + (width+j) < arena
                have h117 : s.machine.nr 117 = leaf := hinv.nr117
                rw [h117]; dsimp [arena, links, dense, stride]; omega
              · apply lt_of_lt_of_le _ (haCounter.trans hcDeg)
                have h121 : s.machine.nr 121 = dense := hinv.nr121
                rw [h121]; dsimp [arena, links]; omega
            · rw [hsR_nr100 153 (by decide) (by decide), hArena]
              have hbelow (v x : ℕ) (hv : v < n) (hx : x < width*2) :
                  vertexTreeBase arena d v + x < degreeHeapBase := by
                have hend := (hEnd v hv).trans hcDeg
                rw [pow_succ] at hend
                change x < 2^d*2 at hx
                omega
              constructor
              · intro w hw
                apply ValidActiveTree.of_agree_below d 1 (htD_forest.tree w hw)
                intro x hx
                exact (hframe_v _ (Or.inl (hbelow w x hw hx))).2
              · intro w hw l hlo hhi hact x hx
                change mV.nm _ = _
                rw [(hframe_v _ (Or.inl (hbelow w x hw ((heapUpdatePath_le hx).trans_lt hhi)))).1]
                exact htD_forest.parents w hw l hlo hhi hact x hx
            · rw [hsR_nr100 135 (by decide) (by decide), h135]
              intro j hj
              change j < 2*width at hj
              have hlt : counterHeapBase + j < degreeHeapBase := Nat.add_lt_add_left hj _
              change mV.rm _ = _ ∧ mV.nm _ = _
              rw [(hframe_v _ (Or.inl hlt)).1, (hframe_v _ (Or.inl hlt)).2]
              change tD.machine.rm _ = _ ∧ tD.machine.nm _ = _
              rw [htD_frame _ (hsep _ hvg_e.1 _ (Nat.le_add_right _ _))
                (hsep _ hvg_e.2.1 _ (Nat.le_add_right _ _)), htD_nm, ← h135]
              exact hinv.counter_heap j hj
          have hsR_heap_deg : MaxHeapInv n width (sR.machine.nr 136) score_mid sR.machine.nm sR.machine.rm := by
            rw [hsR_nr100 136 (by decide) (by decide)]
            change MaxHeapInv n width (s.machine.nr 136) score_mid mV.nm mV.rm
            rw [h136]
            exact hheap_v
          have hsR_cover : ∀ w : Fin n, w ≠ uFin →
              (∀ x ∈ halves uFin.val,
                let idx := sR.machine.nm (b.halfEdgeIdxBase + x)
                (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ w.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ w.val) →
              score_mid w = if η * Δ / 2 < |degree n ref_mid.H w - degree n ref_mid.live w| then 1 else 0 := by
            intro w hwu _
            by_cases hwv : w = vFin
            · subst hwv
              simp [score_mid, ref_mid, degH_v, degG_v]
            · simp only [score_mid, Function.update_of_ne hwv, degreeViolationScore, ref_mid]
              have hne_u : w.val ≠ e.u := fun heq => hwu (Fin.ext heq)
              have hne_v : w.val ≠ e.v := fun heq => hwv (Fin.ext heq)
              rw [degree_filter_id_ne_eq ref.live id e w he_mem
                (hinv.live_sub ▸ ((filter_getD_sublist G liveBool).map Edge.id).nodup hg.1)
                hid hne_u hne_v]
          have hsR_sR_hist : sR.history.2.2.length = s.history.2.2.length := by
            have hd_h := hist_d
            change tD.history = next.history at hd_h
            have hsR_h : sR.history = next.history := by
              exact hd_h
            rw [hsR_h, hnext_run]
            simp [sY, s0, queryPacket]
          obtain ⟨kr, hkr, htrace, H', halves', w', est', H_rem, selectedEdges, hrep⟩ :=
            repairSubroutine_correct_with_trace K n m T η G S ω sR H halves w liveBool' ref_mid uFin
              score_mid hK hg hm hw hη hdense hnp hω rfl (by simp [sR, uFin])
              hinv_sR hsR_heap_deg hsR_cover
          refine ⟨kr + (2 + (kv + (2 + kd))), by
            simp only [hsR_sR_hist, ref_mid, live', uFin, d, ne_eq, decide_not] at hkr hkv hkd_bd ⊢
            omega, H', halves', w', est', H_rem, selectedEdges, ?_⟩
          have htot : (onlineStep P n m 0 T η G true S ω)^[kr + (2 + (kv + (2 + kd)))] next =
              (onlineStep P n m 0 T η G true S ω)^[kr] sR := by
            iterate 4 rw [Function.iterate_add_apply]
            rw [htD_step, htD1_step, htV_step, hsR_step]
          have hsRentry : (onlineStep P n m 0 T η G true S ω)^[2+(kv+(2+kd))] next = sR := by
            iterate 3 rw [Function.iterate_add_apply]
            rw [htD_step,htD1_step,htV_step,hsR_step]
          have htr := htrace.extend (total := kr+(2+(kv+(2+kd)))) hsRentry le_rfl
          rw [htot]
          have hsR_work : sR.work = next.work + (2 + (kv + (2 + kd))) := by
            change tV.work + 2 = _
            change tD1.work + kv + 2 = _
            change tD.work + 2 + kv + 2 = _
            change ((onlineStep (onlineDeletion []) n m 0 T η G true S ω)^[kd] aY).work + 2 + kv + 2 = _
            rw [wk_d]; change aY.work + kd + 2 + kv + 2 = _; simp [aY]; omega
          have hsR_out : sR.outputs = next.outputs := by
            change tV.outputs = _; change tD1.outputs = _; change tD.outputs = _; exact out_d
          rcases hrep with ⟨hinv_fin, hwk_fin, _, _, hhist_len, hout_fin, _, hperm_fin, hrem_fin,
            hsel_len_fin, hedge_fin, hsel_mem_fin, hest_fin⟩
          refine ⟨hinv_fin, by rw [hwk_fin, hsR_work]; change next.work + _ + kr = next.work + _; omega, hout_fin.trans hsR_out,
            by simpa [hsR_sR_hist, ref_mid, live', uFin] using hhist_len, hperm_fin, hrem_fin,
            by simpa only [hsR_sR_hist, ref_mid, live', uFin] using withDrawTrace_intro withTrace htr (sampledBatchPost_of_match withEdges hsel_len_fin hedge_fin), hsel_mem_fin,
            by simpa [hsR_sR_hist, ref_mid, live', uFin, contract] using hest_fin⟩

/-- Includes the counter tick and the actual remaining block size at every gap draw. -/
private theorem sampledLoop_step_with_trace : type_of% (sampledLoopStep true true) := sampledLoopStep true true

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

open scoped Classical

private theorem output_step (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    (onlineStep P n m 0 T η G true S ω s).outputs.length =
      if s.done = false ∧ s.machine.halted = false ∧ P[s.machine.pc]? = some .yield
      then s.outputs.length+1 else s.outputs.length := by
  classical
  by_cases hd : s.done
  · simp [onlineStep,hd]
  by_cases hh : s.machine.halted
  · simp [onlineStep,hh]
  cases he : P[s.machine.pc]? with
  | none => simp [onlineStep,hd,hh,he]
  | some op =>
    cases op <;> simp [onlineStep,hd,hh,he]
    repeat' split
    all_goals simp

private theorem freshQueryCount_from_outputs (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) :
    let run := interaction P n m 0 T η G true S ω
    let out := fun k => (run k).outputs.length
    let count := fun k => (run k).history.2.2.length
    (∀ a b d, a ≤ b → FreshQueryCount P run a d → out b = out a → FreshQueryCount P run b d) ∧
    (∀ a b d, a ≤ b → count a < d → out b = out (a+1) → FreshQueryCount P run b d) ∧
    (∀ k, out k < out (k+1) → awaitsRAMQuery P (run k) (count k)) := by
  classical
  intro run out count
  have hstep (k) : run (k+1) = onlineStep P n m 0 T η G true S ω (run k) := by
    exact Function.iterate_succ_apply' _ _ _
  have ho (k) : out (k+1) = if (run k).done = false ∧ (run k).machine.halted = false ∧
      P[(run k).machine.pc]? = some .yield then out k+1 else out k := by
    change (run (k+1)).outputs.length = _; rw [hstep,output_step]
  have hmo : Monotone out := monotone_nat_of_le_succ (fun k => by rw [ho]; split <;> omega)
  have hmc : Monotone count := monotone_nat_of_le_succ (fun k => by
    change _ ≤ (run (k+1)).history.2.2.length; rw [hstep]; apply onlineStep_drawCount_mono)
  have hinc {k d} (h : awaitsRAMQuery P (run k) d) : out (k+1) = out k+1 := by
    rw [ho,if_pos ⟨h.1,h.2.1,h.2.2.2⟩]
  refine ⟨?_,?_,?_⟩
  · intro a b d _ hf he j hj hy
    by_cases hja : j < a
    · exact hf j hja hy
    have h1 := hmo (show a ≤ j by omega)
    have h2 := hmo (show j+1 ≤ b by omega)
    have h3 := hinc hy
    omega
  · intro a b d _ hd he j hj hy
    by_cases hja : j ≤ a
    · have hm := hmc hja
      have hc : count j = d := hy.2.2.1
      omega
    have h1 := hmo (show a+1 ≤ j by omega)
    have h2 := hmo (show j+1 ≤ b by omega)
    have h3 := hinc hy
    omega
  · intro k hk
    rw [ho] at hk
    split at hk
    · next h => exact ⟨h.1,h.2.1,rfl,h.2.2⟩
    · omega

private theorem freshQueryCount_after_quiet (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (a b d : ℕ) (hab : a ≤ b) :
    let run := interaction P n m 0 T η G true S ω
    (run a).history.2.2.length < d → (run b).outputs = (run a).outputs →
    FreshQueryCount P run b d := by
  intro run hd ho
  apply (freshQueryCount_from_outputs P n m T η G S ω).1 a b d hab _ (congrArg List.length ho)
  intro k hk h
  have hm : Monotone (fun j => (run j).history.2.2.length) := by
    apply monotone_nat_of_le_succ
    intro j
    change _ ≤ ((onlineStep P n m 0 T η G true S ω)^[j+1] _).history.2.2.length
    rw [Function.iterate_succ_apply']; apply onlineStep_drawCount_mono
  exact ((hm hk.le).trans_lt hd).ne h.2.2.1

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem HeaderMatches.choices {n : ℕ} {a b : RefreshState n} (h : HeaderMatches a b) (η Δ : ℝ) :
    counterChoice Δ false a = counterChoice Δ false b ∧ degreeChoice η Δ a = degreeChoice η Δ b := by
  have hp : pairWeights n a.H = pairWeights n b.H := by
    funext u v; exact (h.sampled.map _).sum_eq
  constructor
  · simp only [counterChoice,Bool.false_eq_true,↓reduceIte,h.counters]
  · unfold degreeChoice
    apply congrArg List.head?
    apply List.filter_congr
    intro u _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,degree,hp,h.live]
    exact ⟨fun hh => decide_eq_true hh,fun hh => of_decide_eq_true hh⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

namespace CoupledInput

variable (e : CoupledInput)

namespace Node

variable {e} (a : Node e)

end Node

private theorem run_add (i k : ℕ) : e.run (i+k) = e.step^[i] (e.run k) :=
  Function.iterate_add_apply _ _ _ _

open AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem Aligned.before_horizon {e} {a : Node e} (h : e.Aligned a) (hs : (e.actual e.horizon).stopped = true) :
    a.index < e.horizon := by
  by_contra! hl
  have he := refreshRun_eq_of_stopped e.K e.m e.n e.G e.η e.T e.strategy e.raw _ _ hl hs
  have hfalse := h.active
  change (e.actual a.index).stopped = false at hfalse
  rw [show e.actual a.index = e.actual e.horizon from he, hs] at hfalse
  contradiction

end CoupledInput

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem incident_cap {e : CoupledInput} (v : e.Valid) {L : Graph} (hl : L.Sublist e.G) (u : Fin e.n) :
    (incident L u.val).length ≤ e.G.length ∧ ((incident L u.val).length : ℝ) ≤ e.Δ := by
  have hsub : (incident L u.val).Sublist (incident e.G u.val) := hl.filter _
  refine ⟨(List.length_filter_le _ _).trans hl.length_le,?_⟩
  rw [show e.Δ = _ from initialMaxDegree_eq_natMax e.n e.G v.graph v.weights]
  exact_mod_cast hsub.length_le.trans (mem_le_foldl_max_nat (List.mem_map.mpr
    ⟨u.val,List.mem_range.mpr u.isLt,rfl⟩))

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem find_unique (L : Graph) (edge : Edge) (he : edge ∈ L) (id : ℕ) (hid : edge.id = id)
    (hnd : (L.map Edge.id).Nodup) :
    L.find? (fun z => decide (z.id = id)) = some edge := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    have hd := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp he with rfl | he
    · simp [List.find?,hid]
    · have hx : x.id ≠ id := fun hh => hd.1 (List.mem_map.mpr ⟨edge,he,hid.trans hh.symm⟩)
      simpa [List.find?,hx] using ih he hd.2

private theorem reference_deletion {e : CoupledInput} (v : e.Valid) (a : e.Node) (ha : e.Aligned a)
    (hc : counterChoice e.Δ false a.model = none) (hd : degreeChoice e.η e.Δ a.model = none)
    (ht : a.model.deletions < e.T) (id : ℕ) (edge : Edge) (hu : edge.u < e.n)
    (hm : edge ∈ a.model.live) (hid : edge.id = id) (hs : e.strategy (refPacket a.r) = ([1,id],[])) :
    let src := {a.r with
      live := a.r.live.filter (fun z => z.id ≠ id)
      deletions := a.r.deletions+1
      history := ((refPacket a.r).1++[1,id],(refPacket a.r).2.1,(refPacket a.r).2.2)}
    e.actual (a.index+1) = contract ⟨edge.u,hu⟩ false false (e.raw a.index) src := by
  have hsub := (BudgetReplay.refreshRun_live_deletion_bounds e.K e.m e.n e.G e.η e.T e.strategy e.raw a.index).1
  have hnd : (a.r.live.map Edge.id).Nodup := v.graph.1.sublist (hsub.map _)
  have he := find_unique a.r.live edge (ha.alignedFields.live ▸ hm) id hid hnd
  have hh := ha.alignedFields.choices e.η e.Δ
  have hlt : ¬e.T ≤ a.r.deletions := by rw [← ha.alignedFields.deletions]; omega
  change budgetRefreshStep e.K e.m e.n e.G e.η e.T false e.strategy e.raw a.index a.r = _
  simp only [budgetRefreshStep,ha.active,Bool.false_eq_true,↓reduceIte,ha.pending,←hh.1,hc,←hh.2,hd,
    if_neg hlt]
  dsimp only [refPacket] at hs
  rw [hs]; simp only
  have hfind : a.r.live.find? (fun z => decide (z.id=id)) = some edge := by
    simpa only [decide_eq_true_eq,beq_iff_eq] using he
  rw [hfind]
  simp [hu,refPacket]

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

/-- A repair extends the joint run by one reference contraction and its sampling
queue. Both paths (ordinary repair and accepted deletion) use the same certificate. -/
private theorem repair_node {e : CoupledInput} (v : e.Valid) (a : e.Node) (ha : e.Aligned a)
    (horizon : (e.actual e.horizon).stopped = true)
    (src model : RefreshState e.n) (u : Fin e.n) (flag : Bool) (clock steps : ℕ)
    (start finish : InteractionState) (new rem added : List ℕ)
    (halves' : ℕ → List ℕ) (w' : ℕ → ℝ) (live' : ℕ → Bool) (est' : Fin e.n → ℝ)
    (he : e.run clock = start) (ht : e.run (steps+clock) = finish)
    (same : HeaderMatches model src)
    (hsel : e.actual (a.index+1) = contract u flag false (e.raw a.index) src)
    (hactive : src.stopped = false) (hrefresh : src.refreshes = a.r.refreshes)
    (hsub : model.live.Sublist e.G) (hH : a.model.H = model.H)
    (hperm : new.Perm (rem++added)) (hrem : rem.Perm (a.H.filter fun j =>
      let edge := e.G.getD j ⟨0,0,0,0⟩
      edge.u ≠ u.val ∧ edge.v ≠ u.val))
    (hlive : ∀ j ∈ new, e.G.getD j ⟨0,0,0,0⟩ ∈ model.live)
    (hout : finish.outputs.length = model.deletions) :
    let len := (incident model.live u.val).length
    let selected := gapSelect e.q e.ram (a.draws+1) 0 len
    let nextModel := {model with H := readOutput finish.machine, estimated := est'}
    SampledLoopInv e.K e.n e.m e.T e.η e.G finish new halves' w' live' nextModel →
    RepairDrawTrace e.step start steps a.draws e.q e.ram len →
    added.map (fun j => e.G.getD j ⟨0,0,0,0⟩) = selected.map (fun j => (incident model.live u.val).getD j ⟨0,0,0,0⟩) →
    est' = (contract u flag false (e.ram a.draws) model).estimated →
    finish.history.2.2.length = a.draws+(1+GuardedGapCollector.draws e.q e.ram (a.draws+1) len) →
    FreshQueryCount e.P e.run (steps+clock) finish.history.2.2.length →
    finish.work ≤ a.s.work + 1000*((max 2 e.m).log2+3)^2*(1+(a.halves u.val).length+added.length) →
    ∃ b : e.Node, e.Aligned b ∧ Nonempty (e.RepairRecord a b) ∧ b.s = finish := by
  intro len selected nextModel inv htrace hadded hest hcount hfresh hcost
  obtain ⟨hm,hs,hp,hr,hc⟩ := align_repair v a ha horizon src model u flag clock steps start finish new rem added
    halves' w' est' he same hsel hactive hrefresh hsub hH inv.inv inv.weights hperm hrem htrace hadded hest
  let b : e.Node := ⟨steps+clock,a.index+1+len,nextModel,new,halves',w',live'⟩
  have hbs : b.s = finish := ht
  have hd : b.draws = a.draws+1+GuardedGapCollector.draws e.q e.ram (a.draws+1) len := by
    change b.s.history.2.2.length = _; rw [hbs,hcount,Nat.add_assoc]
  have hi : e.Aligned b := by
    refine ⟨?_,hlive,hm,hp,hs,?_,?_,?_⟩
    · change SampledLoopInv _ _ _ _ _ _ b.s _ _ _ _ _; rw [hbs]; exact inv
    · change b.s.outputs.length = _; rw [hbs]; exact hout
    · rw [hd]; exact hc
    · change FreshQueryCount _ _ _ b.s.history.2.2.length; rw [hbs]; exact hfresh
  refine ⟨b,hi,⟨⟨u,rem,added,hperm,hrem,len,(incident_cap v hsub u).2,?_,hr,by dsimp [b]; omega,?_⟩⟩,hbs⟩
  · simpa only [List.length_map] using congrArg List.length hadded
  · change b.s.work ≤ _; rw [hbs]; exact hcost

/-- One polynomial bounds both the quiet repair and the deletion-plus-repair
instruction counts stated by the compiled loop. -/
private theorem repair_cost_bound (m old add : ℕ) :
    let d := (max 2 m).log2+1
    let stepDeg := (d+1)*(5*d+10)+15*(d+1)+32
    let repair := 1+(30*(d+1)+9*d+52)+(6*old+(d+1)*(5*d+10)+25)+3+
      ((5+93*old)+5+(19+18*(m.log2+1))*(add+1)+5+(1+add*(87+9*d+(d+1)*(5*d+10)))+1)+
      1+(stepDeg+(2*stepDeg+10)*(old+add)+6)+1
    9+(6*(2*(d+1))+22)+(4+stepDeg)+repair ≤ 1000*(d+2)^2*(1+old+add) := by
  intro d stepDeg repair
  have hlog : m.log2 ≤ d := by
    have hm := Nat.log_mono_right (b := 2) (le_max_right 2 m)
    dsimp [d]; simpa only [Nat.log2_eq_log_two] using hm.trans (Nat.le_succ _)
  dsimp only [repair,stepDeg]
  calc
    _ ≤ 9+(6*(2*(d+1))+22)+(4+((d+1)*(5*d+10)+15*(d+1)+32))+
      (1+(30*(d+1)+9*d+52)+(6*old+(d+1)*(5*d+10)+25)+3+
      ((5+93*old)+5+(19+18*(d+1))*(add+1)+5+(1+add*(87+9*d+(d+1)*(5*d+10)))+1)+
      1+(((d+1)*(5*d+10)+15*(d+1)+32)+(2*((d+1)*(5*d+10)+15*(d+1)+32)+10)*(old+add)+6)+1) := by gcongr
    _ ≤ _ := by ring_nf; omega

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem aligned_quiet_repair {e : CoupledInput} (v : e.Valid) (a : e.Node) (ha : e.Aligned a)
    (horizon : (e.actual e.horizon).stopped = true) (u : Fin e.n) (flag : Bool)
    (choice : (flag = true ∧ counterChoice e.Δ false a.model = some u) ∨
      (flag = false ∧ counterChoice e.Δ false a.model = none ∧ degreeChoice e.η e.Δ a.model = some u)) :
    ∃ b : e.Node, e.Aligned b ∧ Nonempty (e.RepairRecord a b) ∧ b.s.outputs = a.s.outputs := by
  let len := (incident a.model.live u.val).length
  let selected := gapSelect e.q e.ram (a.draws+1) 0 len
  let cost := fun add => 1000*((max 2 e.m).log2+3)^2*(1+(a.halves u.val).length+add)
  have hmachine := sampledLoop_step_with_trace e.K e.n e.m e.T e.η e.G e.S e.ram a.s a.H a.halves a.weights
    a.live a.model v.Kpos v.graph v.capacity v.weights v.ηpos v.dense v.sampled v.ramUnit ha.inv ha.outputs
  dsimp only at hmachine
  have exec : ∃ k new hs w est rem added,
      let t := e.step^[k] a.s
      let nextModel := {a.model with H := readOutput t.machine,estimated := est}
      k ≤ cost added.length ∧ SampledLoopInv e.K e.n e.m e.T e.η e.G t new hs w a.live nextModel ∧
      t.work = a.s.work+k ∧ t.outputs = a.s.outputs ∧
      t.history.2.2.length = a.draws+(1+GuardedGapCollector.draws e.q e.ram (a.draws+1) len) ∧
      new.Perm (rem++added) ∧ rem.Perm (a.H.filter fun j =>
        let z := e.G.getD j ⟨0,0,0,0⟩
        z.u ≠ u.val ∧ z.v ≠ u.val) ∧
      RepairDrawTrace e.step a.s k a.draws e.q e.ram len ∧
      added.map (fun j => e.G.getD j ⟨0,0,0,0⟩) = selected.map (fun j => (incident a.model.live u.val).getD j ⟨0,0,0,0⟩) ∧
      (∀ j ∈ added, j < e.G.length ∧ a.live j = true) ∧
      est = (contract u flag false (e.ram a.draws) a.model).estimated := by
    rcases choice with ⟨rfl,hc⟩ | ⟨rfl,hc,hd⟩
    · rw [hc] at hmachine
      obtain ⟨k,hk,new,hs,w,est,rem,added,inv,hwork,ho,_,_,_,hd,hp,hr,⟨ht,hl,hids⟩,hmem,hest⟩ := hmachine
      refine ⟨k,new,hs,w,est,rem,added,?_,inv,hwork,ho,hd,hp,hr,ht,hids,fun j hj => ⟨(hmem j hj).1,(hmem j hj).2.1⟩,hest⟩
      have hb := repair_cost_bound e.m (a.halves u.val).length added.length
      dsimp only at hb
      rw [show (max 2 e.m).log2 + 1 + 2 = (max 2 e.m).log2 + 3 by omega] at hb
      rw [← hl] at hk
      exact hk.trans (by dsimp only [cost]; omega)
    · rw [hc,hd] at hmachine
      obtain ⟨k,hk,new,hs,w,est,rem,added,inv,hwork,ho,_,_,_,hdraw,hp,hr,⟨ht,hl,hids⟩,hmem,hest⟩ := hmachine
      refine ⟨k,new,hs,w,est,rem,added,?_,inv,hwork,ho,hdraw,hp,hr,ht,hids,fun j hj => ⟨(hmem j hj).1,(hmem j hj).2.1⟩,hest⟩
      have hb := repair_cost_bound e.m (a.halves u.val).length added.length
      dsimp only at hb
      rw [show (max 2 e.m).log2 + 1 + 2 = (max 2 e.m).log2 + 3 by omega] at hb
      rw [← hl] at hk
      exact hk.trans (by dsimp only [cost]; omega)
  obtain ⟨k,new,hs,w,est,rem,added,hk,inv,hwork,ho,hdraw,hp,hr,ht,hids,hmem,hest⟩ := exec
  let t := e.step^[k] a.s
  have hclock : e.run (k+a.clock) = t := e.run_add k a.clock
  have hchoices := ha.alignedFields.choices e.η e.Δ
  have hsel : e.actual (a.index+1) = contract u flag false (e.raw a.index) a.r := by
    change budgetRefreshStep e.K e.m e.n e.G e.η e.T false e.strategy e.raw a.index a.r = _
    rcases choice with ⟨rfl,hc⟩ | ⟨rfl,hc,hd⟩ <;>
      simp only [budgetRefreshStep,ha.active,Bool.false_eq_true,↓reduceIte,ha.pending,←hchoices.1,hc]
    simp only [←hchoices.2,hd]
  have hsub : a.model.live.Sublist e.G := ha.alignedFields.live ▸
    (BudgetReplay.refreshRun_live_deletion_bounds e.K e.m e.n e.G e.η e.T e.strategy e.raw a.index).1
  have hlive (j) (hj : j ∈ new) : e.G.getD j ⟨0,0,0,0⟩ ∈ a.model.live := by
    rcases List.mem_append.mp (hp.mem_iff.mp hj) with h | h
    · exact ha.liveEdges j (List.mem_filter.mp (hr.mem_iff.mp h)).1
    · obtain ⟨hj,hl⟩ := hmem j h
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
        using (ha.inv.liveBool_spec j hj).mp hl
  have hf : FreshQueryCount e.P e.run (k+a.clock) t.history.2.2.length := by
    apply freshQueryCount_after_quiet _ _ _ _ _ _ _ _ a.clock _ _ (by omega)
    · change a.draws < _; rw [show t.history.2.2.length = _ from hdraw]; omega
    · exact (congrArg InteractionState.outputs hclock).trans ho
  obtain ⟨b,hb,rec,hbs⟩ := repair_node v a ha horizon a.r a.model u flag a.clock k a.s t new rem added hs w a.live est
    rfl hclock ha.alignedFields hsel ha.active rfl hsub rfl hp hr hlive
    ((congrArg List.length ho).trans ha.outputs) inv ht hids hest hdraw hf
    (by rw [show t.work = _ from hwork]; exact Nat.add_le_add_left hk _)
  exact ⟨b,hb,rec,hbs ▸ ho⟩

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem aligned_yield {e : CoupledInput} (v : e.Valid) (a : e.Node) (ha : e.Aligned a)
    (horizon : (e.actual e.horizon).stopped = true)
    (hc : counterChoice e.Δ false a.model = none) (hd : degreeChoice e.η e.Δ a.model = none) :
    ∃ o, YieldInfo a o ∧ ((∃ k, (e.run k).done = true ∧ (e.run k).outputs = a.s.outputs++[o]) ∨
      ∃ b : e.Node, e.Aligned b ∧ Nonempty (e.RepairRecord a b) ∧ b.s.outputs = a.s.outputs++[o]) := by
  have hmachine := sampledLoop_step_with_trace e.K e.n e.m e.T e.η e.G e.S e.ram a.s a.H a.halves a.weights
    a.live a.model v.Kpos v.graph v.capacity v.weights v.ηpos v.dense v.sampled v.ramUnit ha.inv ha.outputs
  dsimp only at hmachine
  rw [hc,hd] at hmachine
  obtain ⟨ky,hky,hywork,hyhist,hyG,hyout,hymsg,hnext,hbranch⟩ := hmachine
  let clock := ky+a.clock
  let sY := e.step^[ky] a.s
  let next := e.step sY
  let o : Snapshot := ⟨a.model.live,a.model.H,sY.work+1⟩
  have hY : e.run clock = sY := e.run_add _ _
  have hnextClock : e.run (clock+1) = next := by rw [show clock+1 = 1+clock by omega,e.run_add,Function.iterate_one,hY]
  change next.outputs = a.s.outputs++[o] at hnext
  change sY.outputs = a.s.outputs at hyout
  change sY.work = a.s.work+ky at hywork
  have choices := ha.alignedFields.choices e.η e.Δ
  refine ⟨o,⟨rfl,rfl,by dsimp only [o]; omega,by dsimp only [o]; omega,
    ha.pending,choices.1.symm.trans hc,choices.2.symm.trans hd⟩,?_⟩
  split at hbranch
  · left; exact ⟨clock+1, hnextClock ▸ hbranch,hnextClock ▸ hnext⟩
  · rename_i hgo
    change ¬(e.T ≤ a.model.deletions ∨ deliver e.n e.m 0 true a.model.live (e.S (queryPacket sY)) = none) at hgo
    have hT : a.model.deletions < e.T := by by_contra! hh; exact hgo (Or.inl hh)
    obtain ⟨id,idx,edge,hu,hmsg,hedge,hid,hidx,hidxE,_,k,hk,new,hs,w,est,rem,added,
      inv,hwork,ho,hcount,hp,hr,⟨htrace,hlen,hids⟩,hadded,hest⟩ := hbranch
    let u : Fin e.n := ⟨edge.u,hu⟩
    let live := a.model.live.filter (fun z => z.id ≠ id)
    let model := {a.model with live := live, deletions := a.model.deletions+1}
    let src := {a.r with
      live := a.r.live.filter (fun z => z.id ≠ id)
      deletions := a.r.deletions+1
      history := ((refPacket a.r).1++[1,id],(refPacket a.r).2.1,(refPacket a.r).2.2)}
    let t := e.step^[k] next
    let finishClock := k+(clock+1)
    have hclock : e.run finishClock = t := by rw [show e.run finishClock = e.step^[k] (e.run (clock+1)) from e.run_add _ _,hnextClock]
    have same : HeaderMatches model src := ⟨congrArg (List.filter _) ha.alignedFields.live,
      ha.alignedFields.sampled,ha.alignedFields.counters,congrArg (·+1) ha.alignedFields.deletions⟩
    have hmore : sY.outputs.length < next.outputs.length := by rw [hyout,hnext]; simp
    have hpacket := reference_query_eq a ha horizon ky sY next hY rfl hyhist hyout hmore
    have hsel : e.actual (a.index+1) = contract u false false (e.raw a.index) src :=
      reference_deletion v a ha hc hd hT id edge hu hedge hid (hpacket.trans hmsg)
    have hliveSub : model.live.Sublist e.G := by
      have hl : a.model.live.Sublist e.G := ha.alignedFields.live ▸
        (BudgetReplay.refreshRun_live_deletion_bounds e.K e.m e.n e.G e.η e.T e.strategy e.raw a.index).1
      exact List.filter_sublist.trans hl
    have hlive (j) (hj : j ∈ new) : e.G.getD j ⟨0,0,0,0⟩ ∈ model.live := by
      have jlt := inv.inv.memG j hj
      suffices H : Function.update a.live idx false j = true by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem jlt,Option.getD_some] using (inv.liveBool_spec j jlt).mp H
      rcases List.mem_append.mp (hp.mem_iff.mp hj) with hrm | had
      · have hm := List.mem_filter.mp (hr.mem_iff.mp hrm)
        have hne : j ≠ idx := by
          intro he; subst j
          have hn := (of_decide_eq_true hm.2).1
          simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx,Option.getD_some,hidxE] at hn
          exact hn rfl
        rw [Function.update_of_ne hne]
        apply (ha.inv.liveBool_spec j jlt).mpr
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem jlt,Option.getD_some] using ha.liveEdges j hm.1
      · exact (hadded j had).2.1
    have hOut : t.outputs = a.s.outputs++[o] := ho.trans hnext
    have hnum : t.outputs.length = model.deletions := by rw [hOut]; simp [model,ha.outputs]
    have hfresh : FreshQueryCount e.P e.run finishClock t.history.2.2.length := by
      apply (freshQueryCount_from_outputs e.P e.n e.m e.T e.η e.G e.S e.ram).2.1 clock _ _ (by dsimp [finishClock]; omega)
      · change (e.run clock).history.2.2.length < _
        rw [hY,show sY.history = a.s.history from hyhist,show t.history.2.2.length = _ from hcount]; omega
      · change (e.run finishClock).outputs.length = (e.run (clock+1)).outputs.length
        rw [hclock,hnextClock]; exact congrArg List.length ho
    have hyActive := (freshQueryCount_from_outputs e.P e.n e.m e.T e.η e.G e.S e.ram).2.2 clock
      (show (e.run clock).outputs.length < (e.run (clock+1)).outputs.length by rw [hY,hnextClock]; exact hmore)
    change awaitsRAMQuery e.P (e.run clock) _ at hyActive
    rw [hY] at hyActive
    have hnwork : next.work = sY.work+1 := by
      dsimp only [next,step]; unfold onlineStep
      simp only [hyActive.1,hyActive.2.1,Bool.false_eq_true,or_self,↓reduceIte,hyActive.2.2.2]
      repeat' split
      all_goals rfl
    have hcost : t.work ≤ a.s.work + 1000*((max 2 e.m).log2+3)^2*(1+(a.halves u.val).length+added.length) := by
      have hb := repair_cost_bound e.m (a.halves u.val).length added.length
      dsimp only at hb
      rw [show (max 2 e.m).log2+1+2=(max 2 e.m).log2+3 by omega] at hb
      rw [←hlen] at hk
      change t.work = next.work+k at hwork
      rw [hwork,hnwork,hywork]
      dsimp only [u] at hb ⊢; omega
    obtain ⟨b,hb,rec,hbs⟩ := repair_node v a ha horizon src model u false (clock+1) k next t new rem added
      hs w (Function.update a.live idx false) est hnextClock hclock same hsel ha.active rfl hliveSub rfl hp hr
      hlive hnum inv htrace hids hest hcount hfresh hcost
    exact Or.inr ⟨b,hb,rec,hbs ▸ hOut⟩

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem RunPath.aligned {e : CoupledInput} {f a : e.Node} (p : RunPath f a) : e.Aligned a := by
  cases p <;> assumption

/-- The reference stopping horizon forces the matched RAM run to terminate.
Every positive-length transition is a real repair and advances the reference index. -/
private theorem runPath_to_stop {e : CoupledInput} (v : e.Valid) (horizon : (e.actual e.horizon).stopped = true)
    (f a : e.Node) (p : RunPath f a) :
    ∃ b o k, RunPath f b ∧ YieldInfo b o ∧ (e.run k).done = true ∧ (e.run k).outputs = b.s.outputs++[o] := by
  induction hd : e.horizon-a.index using Nat.strong_induction_on generalizing a with
  | h d ih =>
    have ha := p.aligned
    have hlt := ha.before_horizon horizon
    have more (b : e.Node) (hr : e.RepairRecord a b) (hp : RunPath f b) :
        ∃ z o k, RunPath f z ∧ YieldInfo z o ∧ (e.run k).done = true ∧ (e.run k).outputs = z.s.outputs++[o] := by
      have hi := hr.progress
      exact ih (e.horizon-b.index) (by omega) b hp rfl
    have repair (u : Fin e.n) (flag : Bool) (choice :
        (flag = true ∧ counterChoice e.Δ false a.model = some u) ∨
        (flag = false ∧ counterChoice e.Δ false a.model = none ∧ degreeChoice e.η e.Δ a.model = some u)) :
        ∃ z o k, RunPath f z ∧ YieldInfo z o ∧ (e.run k).done = true ∧ (e.run k).outputs = z.s.outputs++[o] := by
      obtain ⟨b,hb,⟨hr⟩,hout⟩ := aligned_quiet_repair v a ha horizon u flag choice
      exact more b hr (.quiet p hb hr hout)
    cases hc : counterChoice e.Δ false a.model with
    | some u => exact repair u true (Or.inl ⟨rfl,hc⟩)
    | none =>
      cases hdeg : degreeChoice e.η e.Δ a.model with
      | some u => exact repair u false (Or.inr ⟨rfl,hc,hdeg⟩)
      | none =>
        obtain ⟨o,hy,hend | ⟨b,hb,⟨hr⟩,hout⟩⟩ := aligned_yield v a ha horizon hc hdeg
        · obtain ⟨k,hk,ho⟩ := hend
          exact ⟨a,o,k,p,hy,hk,ho⟩
        · exact more b hr (.emit p hb o hy hr hout)

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

variable {e : CoupledInput} {f a : e.Node}

private theorem RunPath.first (p : RunPath f a) (empty : f.s.outputs = []) :
    a.s.outputs = [] ∨ ∃ g o rest, a.s.outputs = o::rest ∧ RunPath f g ∧
      g.s.outputs = [] ∧ YieldInfo g o ∧ RunPath g a := by
  induction p with
  | initial => exact Or.inl empty
  | quiet prev hb r hout ih =>
    rcases ih with h | ⟨g,o,rest,hh,hg,he,hy,hp⟩
    · exact Or.inl (hout.trans h)
    · exact Or.inr ⟨g,o,rest,hout.trans hh,hg,he,hy,.quiet hp hb r hout⟩
  | emit prev hb o hy r hout ih =>
    rcases ih with h | ⟨g,o₀,rest,hh,hg,he,hy₀,hp⟩
    · exact Or.inr ⟨_,o,[],by simpa [h] using hout,prev,h,hy,.emit (.initial prev.aligned) hb o hy r hout⟩
    · exact Or.inr ⟨g,o₀,rest++[o],by simpa [hh] using hout,hg,he,hy₀,.emit hp hb o hy r hout⟩

private theorem RunPath.origin (p : RunPath f a) (empty : f.s.outputs = []) (j : ℕ) (o : Snapshot)
    (found : a.s.outputs[j]? = some o) :
    ∃ g, RunPath f g ∧ YieldInfo g o ∧ g.s.outputs.length = j ∧
      ∃ tail, a.s.outputs = g.s.outputs ++ [o] ++ tail := by
  induction p with
  | initial => simp [empty] at found
  | quiet prev _ _ hout ih =>
    obtain ⟨g,hg,hy,hj,t,ht⟩ := ih (hout ▸ found)
    exact ⟨g,hg,hy,hj,t,hout.trans ht⟩
  | @emit x y prev hb o₁ hy r hout ih =>
    rw [hout] at found
    by_cases h : j < x.s.outputs.length
    · rw [List.getElem?_append_left h] at found
      obtain ⟨g,hg,hyo,hj,t,ht⟩ := ih found
      exact ⟨g,hg,hyo,hj,t++[o₁],by rw [hout,ht,List.append_assoc]⟩
    · rw [List.getElem?_append_right (by omega)] at found
      cases hd : j-x.s.outputs.length with
      | zero =>
        have eq : o₁ = o := by simpa [hd] using found
        subst o
        exact ⟨x,prev,hy,by omega,[],by simpa using hout⟩
      | succ k => simp [hd] at found

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

set_option autoImplicit false
open AdaptiveRefresh.Main.RAMImplementation.CoupledInput in
theorem solution (e : CoupledInput) (valid : e.Valid)
    (horizon : (e.actual e.horizon).stopped = true) :
    ∃ stop, (e.run stop).done = true ∧
      ∀ j o, (e.run stop).outputs[j]? = some o →
        ∃ a : e.Node, e.Aligned a ∧ YieldInfo a o ∧ a.s.outputs.length = j := by
  obtain ⟨start, hStart, _, hEmpty, _, _⟩ := aligned_initial e valid
  obtain ⟨last, snapshot, stop, path, hSnapshot, hDone, hOut⟩ :=
    runPath_to_stop valid horizon start start (.initial hStart)
  refine ⟨stop, hDone, ?_⟩
  intro j o ho
  rw [hOut] at ho
  by_cases earlier : j < last.s.outputs.length
  · rw [List.getElem?_append_left earlier] at ho
    obtain ⟨a, hPath, hYield, hCount, _, _⟩ := path.origin hEmpty j o ho
    exact ⟨a, hPath.aligned, hYield, hCount⟩
  · rw [List.getElem?_append_right (by omega)] at ho
    cases h : j - last.s.outputs.length with
    | zero =>
        have hEq : snapshot = o := by simpa [h] using ho
        subst o
        exact ⟨last, path.aligned, hSnapshot, by omega⟩
    | succ i => simp [h] at ho
