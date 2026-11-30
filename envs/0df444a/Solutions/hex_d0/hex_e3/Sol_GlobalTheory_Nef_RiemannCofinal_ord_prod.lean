-- Prove2me | solution 1 for GlobalTheory.Nef.RiemannCofinal.ord_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:09:37.530558+00:00
-- url     : https://prove2.me/submissions/87001658-dc4e-46d8-9a63-1329245cae18

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceIsDVRAndResidueEqGroundStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsManyBoundedByPowStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldZerosFiniteSumOrderEqFinrankStatement
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannInequalityCofinalFunctionField
import Theorems.hex_68.hex_02.Thm_GlobalTheory_Nef_RiemannCofinal_ord_mul
import Theorems.hex_64.hex_55.Thm_GlobalTheory_Nef_RiemannCofinal_ord_one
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef
open GlobalTheory.Nef.RiemannCofinal
variable {k F : Type} [Field k] [Field F] [Algebra k F]
namespace GlobalTheory.Nef.RiemannCofinal
theorem _root_.solution {ι : Type} (v : Place k F) (s : Finset ι) (x : ι → F) (hx : ∀ i ∈ s, x i ≠ 0) :
    ord v (∏ i ∈ s, x i) = ∑ i ∈ s, ord v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ord_mul v (hx a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]
end GlobalTheory.Nef.RiemannCofinal
