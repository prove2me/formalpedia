-- Prove2me | Theorems.hex_20.hex_37.Thm_Formalism_MainNotions_TestSideCounting_restTSOp_of_opF
-- name    : Formalism.MainNotions.TestSideCounting.restTSOp_of_opF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:34.325319+00:00
-- url     : https://prove2.me/theorems/203708ea-694a-506c-8579-faddc187f77c
-- title:
--   Test Side Counting: rest TSOp of op F
-- statement:
--   The Test Side Counting construction uses the rest TSOp of op F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/JetMatrixAlgebra.lean#L331-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/JetMatrixAlgebra.lean#L331-L332

import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
import Definitions.hex_8c.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FormCoreSKXOf
import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideCounting.restTSOp_of_opF (hOp : RestOpF) (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestTSOp D CLa Ck Crk Cdeg := by sorry
