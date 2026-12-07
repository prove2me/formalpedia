-- Prove2me | Theorems.hex_1e.hex_31.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_swap4
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.swap4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:15.275437+00:00
-- url     : https://prove2.me/theorems/1e316ba0-c026-528d-a04f-1c2d932891f3
-- title:
--   GL2 Coordinates: swap4
-- statement:
--   The GL2 Coordinates construction uses the swap4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L73-L92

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
variable (ν : Measure F) [ν.IsAddHaarMeasure]

theorem GlobalTheory.CompanionTheory.GL2Coordinates.swap4 (P : F → F → F → F → ℝ≥0∞)
    (hP : Measurable fun p : F × F × F × F => P p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, P a b c d ∂ν ∂ν ∂ν ∂ν = ∫⁻ c, ∫⁻ d, ∫⁻ a, ∫⁻ b, P a b c d ∂ν ∂ν ∂ν ∂ν := by sorry
