-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Coordinates.measurable_dens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:40:28.986679+00:00
-- url     : https://prove2.me/submissions/05e41be5-ae65-4de8-89be-3dcc23124d7b

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_36.hex_ae.Thm_GroundTheory_LocalField_measurable_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2Coordinates
theorem _root_.solution : Measurable (dens (F := F)) := by
  have hc : Continuous fun g : GL (Fin 2) F => (g.val).det := Continuous.matrix_det Units.continuous_val
  exact ((measurable_modulus.comp hc.measurable).pow_const 2).inv.coe_nnreal_ennreal
end GlobalTheory.CompanionTheory.GL2Coordinates
