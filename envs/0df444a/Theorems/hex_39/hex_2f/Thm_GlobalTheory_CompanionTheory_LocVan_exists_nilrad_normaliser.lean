-- Prove2me | Theorems.hex_39.hex_2f.Thm_GlobalTheory_CompanionTheory_LocVan_exists_nilrad_normaliser
-- name    : GlobalTheory.CompanionTheory.LocVan.exists_nilrad_normaliser
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:36.833399+00:00
-- url     : https://prove2.me/theorems/392fb13c-ce0e-5532-9bfe-2a53d40e25ed
-- title:
--   Loc Van: exists nilrad normaliser
-- statement:
--   The Loc Van construction uses the exists nilrad normaliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightNilradicalIntegralOne.lean#L50-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightNilradicalIntegralOne.lean#L50-L90

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_58.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightNilradicalIntegralOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan

theorem GlobalTheory.CompanionTheory.LocVan.exists_nilrad_normaliser : ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)]
  (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (hW : W₁ ≤ W₂) [MeasurableSpace (nilrad W₁ W₂)]
  [BorelSpace (nilrad W₁ W₂)] (ν : Measure (nilrad W₁ W₂)) [ν.IsAddHaarMeasure],
  (∀ Y : nilrad W₁ W₂, MeasurePreserving (nmul hW Y) ν ν) →
  ∃ w : GL (Fin n) ℂ → ℝ≥0∞, Measurable w ∧
    ∀ g : GL (Fin n) ℂ, ∫⁻ X, w ((uOf X)⁻¹ * g) ∂ν = 1 := by sorry
