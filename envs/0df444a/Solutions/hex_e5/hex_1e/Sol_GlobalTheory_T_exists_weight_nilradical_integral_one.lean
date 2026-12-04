-- Prove2me | solution 1 for GlobalTheory.T.exists_weight_nilradical_integral_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:25:05.847576+00:00
-- url     : https://prove2.me/submissions/36177f1b-914a-4b1d-9cb2-9c03b79875b3

import Mathlib
import Definitions.hex_58.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightNilradicalIntegralOne
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightNilradicalIntegralOneStatement
import Theorems.hex_39.hex_2f.Thm_GlobalTheory_CompanionTheory_LocVan_exists_nilrad_normaliser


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)]
  (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (hW : W₁ ≤ W₂) [MeasurableSpace (nilrad W₁ W₂)]
  [BorelSpace (nilrad W₁ W₂)] (ν : Measure (nilrad W₁ W₂)) [ν.IsAddHaarMeasure],
  (∀ Y : nilrad W₁ W₂, MeasurePreserving (nmul hW Y) ν ν) →
  ∃ w : GL (Fin n) ℂ → ℝ≥0∞, Measurable w ∧
    ∀ g : GL (Fin n) ℂ, ∫⁻ X, w ((uOf X)⁻¹ * g) ∂ν = 1 := by
  first | exact @GlobalTheory.CompanionTheory.LocVan.exists_nilrad_normaliser | exact GlobalTheory.CompanionTheory.LocVan.exists_nilrad_normaliser | (intros; apply GlobalTheory.CompanionTheory.LocVan.exists_nilrad_normaliser <;> assumption)
end _root_.GlobalTheory.T
