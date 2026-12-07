-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RwKF.modulus_map_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:30.392871+00:00
-- url     : https://prove2.me/submissions/a1ea4e2d-3325-4a70-aab9-73b5fb154abe

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdChEOfOrdUnif
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_75.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilMaxCompactFixedVector
import Theorems.hex_e1.hex_1d.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_norm
import Theorems.hex_ea.hex_90.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_norm_algebraMap_eq_sq
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th Ad3.K.GL2LocalData
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RwKF
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.RwKF
theorem _root_.solution {e : F} (he : modulus e = 1) : modulus (algebraMap F E e) = 1 := by
  rw [← modulus_norm (K := F), norm_algebraMap_eq_sq, pow_two, modulus_mul, he, one_mul]
end GlobalTheory.CompanionTheory.RwKF
