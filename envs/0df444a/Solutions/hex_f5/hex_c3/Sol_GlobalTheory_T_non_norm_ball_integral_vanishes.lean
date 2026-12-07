-- Prove2me | solution 1 for GlobalTheory.T.non_norm_ball_integral_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:12:41.024641+00:00
-- url     : https://prove2.me/submissions/9ade1176-67d7-45d7-8c3d-727176e0b3ee

import Mathlib
import Definitions.hex_36.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormBallIntegralVanishes
import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_f1.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormBallIntegralVanishesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_22.hex_73.Thm_GlobalTheory_CompanionTheory_NormFib_map_norm_add_translate_eq_smul
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (algebraMap F E) → ∀ a : Fˣ, a ∉ (normUnits F E).range → ∃ κ : NNReal,
  (multHaar E).map (normUnits F E) + (multHaar E).map (fun x => a * normUnits F E x) = κ • multHaar F := by
  first | exact @GlobalTheory.CompanionTheory.NormFib.map_norm_add_translate_eq_smul | exact GlobalTheory.CompanionTheory.NormFib.map_norm_add_translate_eq_smul | (intros; apply GlobalTheory.CompanionTheory.NormFib.map_norm_add_translate_eq_smul <;> assumption)
end _root_.GlobalTheory.T
