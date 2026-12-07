-- Prove2me | Theorems.hex_31.hex_e6.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_key
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:25.571868+00:00
-- url     : https://prove2.me/theorems/31e618b8-b38c-5f77-9c78-707ba371e522
-- title:
--   GL2 Coordinates: key
-- statement:
--   The GL2 Coordinates construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L276-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L276-L297

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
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

theorem GlobalTheory.CompanionTheory.GL2Coordinates.key (f : GL (Fin 2) F → ℝ≥0∞) {y : F} (hy : y ≠ 0) (t : F) {r : Fin 2 → F} (h1 : r 1 ≠ 0) :
    (modulus y : ℝ≥0∞) * Hf f (mat4 (y * r 0, y * r 1, -(t * r 0) - 1 / r 1, -(t * r 1))) =
      f (dg2 (Units.mk0 y hy) 1 * w0 * uni2 t * hr r) * ENNReal.ofReal ((modulus y : ℝ) ^ (-1 : ℤ)) := by sorry
