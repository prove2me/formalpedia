-- Prove2me | Theorems.hex_1a.hex_d5.Thm_PositivityTheory_KB_SpectralGap_GlueK_coe_toK_toGL
-- name    : PositivityTheory.KB.SpectralGap.GlueK.coe_toK_toGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:12:05.809571+00:00
-- url     : https://prove2.me/theorems/1ad5b4be-8295-533b-857d-8442a53e6313
-- title:
--   Glue K: coe to K to GL
-- statement:
--   The Glue K construction uses the coe to K to GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueK.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueK.lean#L29-L31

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

theorem PositivityTheory.KB.SpectralGap.GlueK.coe_toK_toGL (a : Matrix.SpecialLinearGroup (Fin N) (𝓞 L)) :
    ((toK L N (Matrix.SpecialLinearGroup.toGL a) : GK L N) : Matrix (Fin N) (Fin N) L) =
      ((iO L N a : Matrix.SpecialLinearGroup (Fin N) L) : Matrix (Fin N) (Fin N) L) := by sorry
