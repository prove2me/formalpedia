-- Prove2me | solution 1 for GlobalTheory.Nef.val_le_exp_of_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:59:49.750497+00:00
-- url     : https://prove2.me/submissions/a508516a-67dd-4972-a835-8108cc62f2e5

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
namespace GlobalTheory.Nef
theorem _root_.solution (v : Place k F) (x : F) (d : ℤ) (hd : 0 ≤ d) (h : -d ≤ ord v x) :
    v.1 x ≤ WithZero.exp d := by
  by_cases hx : v.1 x = 0
  · rw [hx]; exact zero_le'
  · rw [← WithZero.exp_log hx, WithZero.exp_le_exp]
    unfold ord at h; omega
end GlobalTheory.Nef
