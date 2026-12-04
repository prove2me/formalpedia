-- Prove2me | solution 1 for GlobalTheory.FunObj.isFunForm_iff_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:03:04.38999+00:00
-- url     : https://prove2.me/submissions/e72a6e98-dae7-4388-b4ac-7ff414bdec92

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCofactorTwistDualWeyl
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylLatticeExistsCofactorTwistDual
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationDualWeightInvolutive
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowActEquivariant
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Theorems.hex_89.hex_c1.Thm_GlobalTheory_FunObj_funExp_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker Formalism.GradedWeylDivisibility GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.FunObj
variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ} (σ : ι → DomWeight n)
namespace GlobalTheory.FunObj
theorem _root_.solution (F : VV K σ) (f : VV K fun τ => (σ τ).dual) :
    IsFunForm σ F f ↔ FunRel (fun τ => funExp (σ τ)) F.1 f.1 := by
  unfold IsFunForm FunRel
  have hB : (∏ τ, frDet K n τ ^ (-(σ τ).dual.detShift - (σ τ).detShift).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (funFrDet_ne_zero τ)
  have hA : ∏ τ, frDet K n τ ^ (∑ a, (σ τ).natW a) = (∏ τ, frDet K n τ ^ funExp (σ τ)) *
      ∏ τ, frDet K n τ ^ (-(σ τ).dual.detShift - (σ τ).detShift).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← pow_add, funExp_add]
  rw [hA]
  constructor
  · intro h
    apply mul_right_cancel₀ hB
    rw [← h]
    ring
  · intro h
    rw [← h]
    ring
end GlobalTheory.FunObj
