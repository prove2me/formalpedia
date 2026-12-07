-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementGaussK.gaussK_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:33.848197+00:00
-- url     : https://prove2.me/submissions/45e8452c-9cad-466c-a05b-6d2f1a5c974f

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_fe.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeGaussian
import Theorems.hex_d2.hex_44.Thm_GlobalTheory_CompanionTheory_GodementGaussK_euc_norm_sq
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply



set_option autoImplicit false
open Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementGaussK
namespace GlobalTheory.CompanionTheory.GodementGaussK
theorem _root_.solution (p : M23 × (Fin 2 → ℂ)) :
    gaussK p = Complex.exp (-(2 * Real.pi : ℂ) *
      ((∑ r, ∑ c, ‖p.1 r c‖ ^ 2 + ∑ a, ‖p.2 a‖ ^ 2 : ℝ) : ℂ)) := by
  rw [gaussK, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    GroundTheory.Global.gaussianSchwartz_apply, euc_norm_sq, Complex.ofReal_exp]
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.GodementGaussK
