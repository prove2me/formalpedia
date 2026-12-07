-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJMeas.continuous_mp_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:49.694011+00:00
-- url     : https://prove2.me/submissions/e13bd271-b920-4c83-899f-2daf390c9117

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_0d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableGodementJacquetDual
import Theorems.hex_c8.hex_a8.Thm_GlobalTheory_CompanionTheory_GJMeas_continuous_detUnit
import Theorems.hex_7f.hex_aa.Thm_GroundTheory_LocalField_continuous_modulus
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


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
theorem _root_.solution (z : ℂ) :
    Continuous fun g : GL (Fin 2) F => mp (GeneralLinearGroup.det g) z := by
  have h1 : Continuous fun g : GL (Fin 2) F =>
      ((modulus (((GeneralLinearGroup.det g : Fˣ)) : F) : ℝ) : ℂ) := by
    have h2 : Continuous fun g : GL (Fin 2) F => modulus (((GeneralLinearGroup.det g : Fˣ)) : F) :=
      continuous_modulus.comp (Units.continuous_val.comp continuous_detUnit)
    exact Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp h2)
  refine h1.cpow continuous_const fun g => ?_
  refine Complex.ofReal_mem_slitPlane.2 ?_
  exact_mod_cast modulus_pos (Units.ne_zero _)
end GlobalTheory.CompanionTheory.GJMeas
