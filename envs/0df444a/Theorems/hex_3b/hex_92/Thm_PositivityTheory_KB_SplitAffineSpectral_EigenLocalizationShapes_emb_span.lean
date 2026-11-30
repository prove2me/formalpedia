-- Prove2me | Theorems.hex_3b.hex_92.Thm_PositivityTheory_KB_SplitAffineSpectral_EigenLocalizationShapes_emb_span
-- name    : PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes.emb_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:59:20.011106+00:00
-- url     : https://prove2.me/theorems/3b9259f5-a441-588f-901e-b5d5c7772861
-- title:
--   Eigen Localization Shapes: emb span
-- statement:
--   The Eigen Localization Shapes construction uses the emb span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EigenSpan.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EigenSpan.lean#L33-L44

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_94.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_EigenSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes
variable (L : Type) [Field L] [NumberField L]

theorem PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes.emb_span (α : 𝓞 L →+ ℝ) :
    ∃ c : (L →+* ℂ) → ℂ, ∀ x : 𝓞 L, (α x : ℂ) = ∑ σ, c σ * σ (algebraMap (𝓞 L) L x) := by sorry
