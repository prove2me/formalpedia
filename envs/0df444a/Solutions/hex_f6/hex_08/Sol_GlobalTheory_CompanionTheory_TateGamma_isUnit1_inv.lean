-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateGamma.isUnit1_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:19.795526+00:00
-- url     : https://prove2.me/submissions/735e26c1-25f0-4ef1-8be8-f0692eb63308

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_48.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaFactor
import Theorems.hex_66.hex_21.Thm_GroundTheory_LocalField_continuous_quasiChar_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.LocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateGamma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.TateGamma
theorem _root_.solution {c : Fˣ →* ℂˣ} (hc : Ad3.IsUnit1 c) : Ad3.IsUnit1 c⁻¹ :=
  ⟨continuous_quasiChar_inv hc.1, fun x => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hc.2, inv_one]⟩
end GlobalTheory.CompanionTheory.TateGamma
