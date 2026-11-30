-- Prove2me | solution 1 for GlobalTheory.T.functionFieldPlace_sum_order_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T02:05:03.294726+00:00
-- url     : https://prove2.me/submissions/b0829690-e36b-4d78-a4db-17443e172633

import Mathlib
import Definitions.hex_bf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceSumOrderEqFinrank
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_10.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceSumOrderEqFinrankStatement
import Theorems.hex_c1.hex_71.Thm_GlobalTheory_Nef_FundId_sum_ord_eq_finrank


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E], IsFF k F →
  ∀ ρ : Place k E → Place k F, IsRes ρ → ∀ (v : Place k F) (π : F), π ≠ 0 → ord v π = 1 → {p | ρ p = v}.Finite ∧ ∑ᶠ p ∈ {p | ρ p = v}, ord p (algebraMap F E π) = Module.finrank F E := by
  first | exact @GlobalTheory.Nef.FundId.sum_ord_eq_finrank | exact GlobalTheory.Nef.FundId.sum_ord_eq_finrank | (intros; apply GlobalTheory.Nef.FundId.sum_ord_eq_finrank <;> assumption)
end _root_.GlobalTheory.T
