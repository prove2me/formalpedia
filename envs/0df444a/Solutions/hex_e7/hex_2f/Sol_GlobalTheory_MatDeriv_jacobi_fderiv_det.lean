-- Prove2me | solution 1 for GlobalTheory.MatDeriv.jacobi_fderiv_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:19:08.761508+00:00
-- url     : https://prove2.me/submissions/d56abc9c-8a3a-4d91-aa5b-d0738151c06a

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Theorems.hex_aa.hex_3e.Thm_P2M_GlobalTheory_MatDeriv_trace_adjugate_mul_eq_sum_perm__7640c5ddc54e
import Theorems.hex_52.hex_2b.Thm_GlobalTheory_MatDeriv_hasFDerivAt_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatDeriv
namespace GlobalTheory.MatDeriv
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (B : E → Matrix (Fin n) (Fin n) ℂ) (w : E), (∀ a b, DifferentiableAt ℝ (fun w' => B w' a b) w) →
    DifferentiableAt ℝ (fun w' => (B w').det) w ∧
      ∀ ξ : E, fderiv ℝ (fun w' => (B w').det) w ξ = ((B w).adjugate * dMat B w ξ).trace := by
  intro E _ _ n B w hB
  have h := hasFDerivAt_det B w hB
  refine ⟨h.differentiableAt, fun ξ => ?_⟩
  rw [h.fderiv, trace_adjugate_mul_eq_sum_perm']
  simp [dMat, ContinuousLinearMap.sum_apply, Finset.smul_sum, smul_eq_mul, Finset.mul_sum]
end GlobalTheory.MatDeriv
