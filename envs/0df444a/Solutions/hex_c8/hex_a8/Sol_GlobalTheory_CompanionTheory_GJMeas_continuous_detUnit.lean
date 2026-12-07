-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJMeas.continuous_detUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:28.995588+00:00
-- url     : https://prove2.me/submissions/51f3768c-03c5-481b-996a-61f8404adf5a

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_0d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableGodementJacquetDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJMeas
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJMeas
theorem _root_.solution : Continuous (GeneralLinearGroup.det : GL (Fin 2) F → Fˣ) := by
  rw [Units.continuous_iff]
  constructor
  · exact Continuous.matrix_det Units.continuous_val
  · have : Continuous fun g : GL (Fin 2) F => ((g⁻¹ : GL (Fin 2) F).val).det :=
      Continuous.matrix_det (Units.continuous_val.comp continuous_inv)
    convert this using 2 with g
    rw [← map_inv]
    rfl
end GlobalTheory.CompanionTheory.GJMeas
