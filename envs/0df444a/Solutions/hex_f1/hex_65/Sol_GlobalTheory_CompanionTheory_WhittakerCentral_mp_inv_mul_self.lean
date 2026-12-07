-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerCentral.mp_inv_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:09.855327+00:00
-- url     : https://prove2.me/submissions/6eb51278-2614-4f7d-af5d-2342bb526376

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Theorems.hex_ae.hex_70.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_mp_mul
import Theorems.hex_e0.hex_27.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_mp_one_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerCentral
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WhittakerCentral
theorem _root_.solution (a : Fˣ) (s : ℂ) : mp a⁻¹ s * mp a s = 1 := by
  rw [← mp_mul, inv_mul_cancel, mp_one_left]
end GlobalTheory.CompanionTheory.WhittakerCentral
