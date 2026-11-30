-- Prove2me | solution 1 for GlobalTheory.IwaFam.unimod_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:54:06.874392+00:00
-- url     : https://prove2.me/submissions/810548af-42f0-437e-a6b3-5e8c5a6d3529

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdmissibleFamily
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_T_functionField_finite_support_sum_order_eq_zero
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.IwaFam
open Matrix
variable {k F : Type} [Field k] [Field F] [Algebra k F]
namespace GlobalTheory.IwaFam
theorem _root_.solution [IsAlgClosed k] [CharZero k] (hF : IsFF k F) {n : ℕ} (h : Matrix (Fin n) (Fin n) F) (hd : h.det ≠ 0) :
    {v : Place k F | ¬ Unimod v h}.Finite := by
  have fin1 : ∀ c : F, {v : Place k F | ¬ v.1 c ≤ 1}.Finite := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · exact (GlobalTheory.T.functionField_finite_support_sum_order_eq_zero k F hF c hc).1.subset fun v hv h1 => hv (le_of_eq h1)
  refine ((GlobalTheory.T.functionField_finite_support_sum_order_eq_zero k F hF _ hd).1.union (Set.finite_iUnion fun p : Fin n × Fin n => fin1 (h p.1 p.2))).subset ?_
  intro v hv
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion]
  by_contra hc; push_neg at hc
  exact hv ⟨fun i j => hc.2 (i, j), hc.1⟩
end GlobalTheory.IwaFam
