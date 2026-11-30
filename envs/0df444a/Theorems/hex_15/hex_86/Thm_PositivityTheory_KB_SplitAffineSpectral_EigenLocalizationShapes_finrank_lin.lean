-- Prove2me | Theorems.hex_15.hex_86.Thm_PositivityTheory_KB_SplitAffineSpectral_EigenLocalizationShapes_finrank_lin
-- name    : PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes.finrank_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:59:42.69+00:00
-- url     : https://prove2.me/theorems/1586b374-20d6-56ce-8f40-d13e5a810238
-- title:
--   Eigen Localization Shapes: finrank lin
-- statement:
--   The Eigen Localization Shapes construction uses the finrank lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EigenSpan.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EigenSpan.lean#L30-L31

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

theorem PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes.finrank_lin : Module.finrank ℂ (𝓞 L →ₗ[ℤ] ℂ) = Fintype.card (L →+* ℂ) := by sorry
