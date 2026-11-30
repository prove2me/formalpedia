-- Prove2me | solution 1 for P2M_PositivityTheory_KB_WhittakerCocycle_intS__congr_d76d003ef880
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:41.143737+00:00
-- url     : https://prove2.me/submissions/0b47be50-48a0-4c85-b9ee-65f190bf508f

import Definitions.hex_dd.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_SimplexMem
import Definitions.hex_1b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_IntegrableOnSimp
import Theorems.hex_ee.hex_01.Thm_P2M_PositivityTheory_KB_WhittakerCocycle_isClosed_simp__fd7fa85d3b54
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Set Filter Topology MeasureTheory
namespace PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem simplex_point_mem_of_convex_of_mem_simp' {U : Set V} (hU : Convex ℝ U) {q : ℕ} {y : Fin (q + 1) → V}
    (hy : ∀ j, y j ∈ U) {t : Fin q → ℝ} (ht : t ∈ simp' q) :
    y 0 + ∑ j, t j • (y j.succ - y 0) ∈ U := by
  have e : y 0 + ∑ j, t j • (y j.succ - y 0) =
      ∑ i : Fin (q + 1), (Fin.cons (1 - ∑ j, t j) t : Fin (q + 1) → ℝ) i • y i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul,
      one_smul]
    abel
  rw [e]
  refine hU.sum_mem (fun i _ => ?_) ?_ (fun i _ => hy i)
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      linarith [ht.2]
    · simp only [Fin.cons_succ]
      exact ht.1 j
  · rw [Fin.sum_univ_succ]
    simp
end PositivityTheory.KB.WhittakerCocycle
end
end

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {U : Set V} (hU : Convex ℝ U) {q : ℕ} {ω ω' : V → V [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ x ∈ U, ω x = ω' x) {y : Fin (q + 1) → V} (hy : ∀ j, y j ∈ U) :
    intS' ω y = intS' ω' y := by
  unfold intS'
  refine setIntegral_congr_fun (isClosed_simp' q).measurableSet fun t ht => ?_
  simp only [h _ (simplex_point_mem_of_convex_of_mem_simp' hU hy ht)]
end PositivityTheory.KB.WhittakerCocycle
