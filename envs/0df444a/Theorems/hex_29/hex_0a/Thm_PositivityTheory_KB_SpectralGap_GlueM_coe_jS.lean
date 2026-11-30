-- Prove2me | Theorems.hex_29.hex_0a.Thm_PositivityTheory_KB_SpectralGap_GlueM_coe_jS
-- name    : PositivityTheory.KB.SpectralGap.GlueM.coe_jS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:13:25.10979+00:00
-- url     : https://prove2.me/theorems/290ace9c-5415-5abb-92f3-07bfd904099f
-- title:
--   Glue M: coe j S
-- statement:
--   The Glue M construction uses the coe j S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueM.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PGlueM.lean#L30-L32

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)

theorem PositivityTheory.KB.SpectralGap.GlueM.coe_jS (g : Matrix.SpecialLinearGroup (Fin N) L) (w : InfinitePlace L) :
    ((jS L N g w : Matrix.SpecialLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (g : Matrix (Fin N) (Fin N) L).map w.embedding := by sorry
