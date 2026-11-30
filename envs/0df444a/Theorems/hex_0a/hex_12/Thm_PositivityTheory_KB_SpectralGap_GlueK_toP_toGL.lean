-- Prove2me | Theorems.hex_0a.hex_12.Thm_PositivityTheory_KB_SpectralGap_GlueK_toP_toGL
-- name    : PositivityTheory.KB.SpectralGap.GlueK.toP_toGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:12:08.553073+00:00
-- url     : https://prove2.me/theorems/0a12bfb2-8f97-5bef-a380-d2ee779eabc3
-- title:
--   Glue K: to P to GL
-- statement:
--   The Glue K construction uses the to P to GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueK.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueK.lean#L132-L136

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_62.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueK
variable (L : Type) [Field L] [NumberField L] (N : ℕ)

theorem PositivityTheory.KB.SpectralGap.GlueK.toP_toGL (a : Matrix.SpecialLinearGroup (Fin N) (𝓞 L)) :
    toP L N (toK L N (Matrix.SpecialLinearGroup.toGL a)) = ofS L N (jS L N (iO L N a)) := by sorry
