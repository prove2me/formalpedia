-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJHaar.rho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:58.777781+00:00
-- url     : https://prove2.me/submissions/58caa15c-ee19-43a9-bb90-6cda28f1b5ea

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Theorems.hex_02.hex_dd.Thm_GroundTheory_LocalField_distribHaarChar_eq_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJHaar
theorem _root_.solution (g : GL (Fin 2) F) :
    rho g = (((modulus (g : Matrix (Fin 2) (Fin 2) F).det ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [rho, distribHaarChar_eq_modulus, Matrix.GeneralLinearGroup.val_det_apply]
end GlobalTheory.CompanionTheory.GJHaar
