-- Prove2me | Theorems.hex_05.hex_f1.Thm_GlobalTheory_Nef_val_algebraMap_le_one
-- name    : GlobalTheory.Nef.val_algebraMap_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:35.138177+00:00
-- url     : https://prove2.me/theorems/05f1889d-5740-553c-bc2c-60ace117b06a
-- title:
--   Nef: val algebra Map le one
-- statement:
--   The Nef construction uses the val algebra Map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionOfLargeAdelicDegree.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionOfLargeAdelicDegree.lean#L27-L30

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_fb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannInequalityCofinalFunctionFieldStatement
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceLocalIndexColengthStatement
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceLocalIndexScaledUniformiserStatement
import Definitions.hex_a1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroLinearCombinationMemCommonKernelStatement
import Definitions.hex_98.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfLargeAdelicDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem GlobalTheory.Nef.val_algebraMap_le_one (v : Place k F) (c : k) : v.1 (algebraMap k F c) ≤ 1 := by sorry
