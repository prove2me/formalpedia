-- Prove2me | Theorems.hex_04.hex_07.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_lint_hG
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.lint_hG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:10.498465+00:00
-- url     : https://prove2.me/theorems/04079410-0122-5130-a32a-17c0b28386a4
-- title:
--   GL2 Coordinates: lint h G
-- statement:
--   The GL2 Coordinates construction uses the lint h G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L242-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L242-L259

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

theorem GlobalTheory.CompanionTheory.GL2Coordinates.lint_hG (ψ : AddChar F Circle) (f : GL (Fin 2) F → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂LFS.hG ψ = ∫⁻ x, Hf f x ∂(Measure.pi fun _ : Fin 2 × Fin 2 => selfDualMeasure ψ) := by sorry
