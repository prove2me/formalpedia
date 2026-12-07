-- Prove2me | solution 1 for Ad3.LR.B.Ibp.Ddiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:24.025911+00:00
-- url     : https://prove2.me/submissions/97529bb1-30a6-43af-a49e-7235fa8511a0

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Theorems.hex_67.hex_87.Thm_Ad3_LR_B_Ibp_hasFDerivAt_Pm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
open Ad3.LR.B.Ibp
namespace Ad3.LR.B.Ibp
theorem _root_.solution (Ψ : M23 → ℂ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (h : M22) (E0 : M23) (k : ℕ) :
    Differentiable ℝ (fun x => iteratedFDeriv ℝ k Ψ (Pm h x) (fun _ => E0)) := by
  have hA : Differentiable ℝ (iteratedFDeriv ℝ k Ψ) :=
    hΨ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)
  exact (hA.continuousMultilinear_apply_const _).comp fun x => (hasFDerivAt_Pm h x).differentiableAt
end Ad3.LR.B.Ibp
