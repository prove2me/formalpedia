-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.sum_mul_coPtSb_eq_sum_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:04:08.194452+00:00
-- url     : https://prove2.me/submissions/ecfa30e1-8271-4e0f-91bf-6bb6e7c36e4d

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]
namespace GlobalTheory.LambdaValuationPowers
theorem _root_.solution (N p m k : ℕ) [NeZero N] (ψ : DirichletCharacter K (p ^ m)) (χ : DirichletCharacter K N)
    (c d x : ℤ) (s : ℕ) :
    ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) * coPtSb N p m k ψ c d (x * ((δ : ZMod N).val : ℤ)) ((δ : ZMod N).val : ℤ) s =
      ∑ δ : (ZMod N)ˣ, χ⁻¹ (δ : ZMod N) *
        coPtSb N p m k ψ c d (x * (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ)) (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ) s := by
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun δ => ?_
  have : χ⁻¹ ((δ⁻¹ : (ZMod N)ˣ) : ZMod N) = χ (δ : ZMod N) := by
    rw [MulChar.inv_apply_eq_inv', ← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom, map_inv, Units.val_inv_eq_inv_val, inv_inv]
  simp only [Equiv.inv_apply, inv_inv, this]
end GlobalTheory.LambdaValuationPowers
