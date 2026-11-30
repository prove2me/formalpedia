-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertIndex.latIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:03.640652+00:00
-- url     : https://prove2.me/submissions/145e784a-9534-48d7-9772-4467df38e9c2

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_2a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexUpLatEqProd
import Definitions.hex_b0.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LatticeIndexOfSmith
import Theorems.hex_8a.hex_f7.Thm_GlobalTheory_CompanionTheory_InertIndex_mem_boxLat
import Theorems.hex_56.hex_78.Thm_GlobalTheory_CompanionTheory_InertIndex_relIndex_boxLat
import Theorems.hex_ff.hex_50.Thm_GlobalTheory_CompanionTheory_InertIndex_mem_intL_iff
import Theorems.hex_75.hex_14.Thm_GlobalTheory_CompanionTheory_InertIndex_vecMul_mem_intV
import Theorems.hex_45.hex_a8.Thm_GlobalTheory_CompanionTheory_InertIndex_v_zpow
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_CompanionTheory_InertIndex_mem_preLat_iff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_6d.hex_10.Thm_GlobalTheory_BorelUMod_UpLatIndex_mem_ordBall
import Theorems.hex_0e.hex_ec.Thm_GlobalTheory_BorelUMod_UpLatIndex_relIndex_ordBall
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_5f.hex_d8.Thm_GlobalTheory_InertZeta_IsInt_mul
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_InertZeta_blk_last
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_InertZeta_blk_mid
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_InertZeta_blk_zero
import Theorems.hex_c8.hex_d3.Thm_GlobalTheory_InertZeta_mem_intV
import Theorems.hex_45.hex_e6.Thm_GlobalTheory_InertZeta_v_det_eq_one
import Theorems.hex_94.hex_6b.Thm_GlobalTheory_InertZeta_val_mid
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.InertZeta.blk_last
attribute [local simp] GlobalTheory.InertZeta.blk_mid
attribute [local simp] GlobalTheory.InertZeta.blk_zero
attribute [local simp] GlobalTheory.InertZeta.val_mid
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero



set_option autoImplicit false
open Formalism.UG Matrix GlobalTheory.InertZeta GlobalTheory.BorelUMod.UpLatIndex
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertIndex
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.InertIndex
theorem _root_.solution (hS : Smith) : LatIndex := by
  intro L _ _ ϖ σ q n hU A k hA hk
  have hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ) := hU.2.2.2.1
  have hdet : A.det ≠ 0 := fun h => by
    rw [h, map_zero] at hk; exact WithZero.exp_ne_zero hk.symm
  obtain ⟨d, a, a', b, b', ha, ha', hb, hb', ea, eb, hAe⟩ := hS L ϖ n hϖ A hdet
  have ea' : a * a' = 1 := mul_eq_one_comm.1 ea
  have eb' : b' * b = 1 := mul_eq_one_comm.1 eb
  have hDe : Matrix.diagonal (fun i => ϖ ^ d i) = a' * A * b' := by
    rw [hAe]
    calc _ = (a' * a) * Matrix.diagonal (fun i => ϖ ^ d i) * (b * b') := by rw [ea, eb]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hD : IsInt (Matrix.diagonal (fun i => ϖ ^ d i)) := hDe ▸ (ha'.mul hA).mul hb'
  have hd : ∀ i, 0 ≤ d i := fun i => by
    have h := hD i i
    rw [Matrix.diagonal_apply_eq, mem_intL_iff, v_zpow hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    omega
  have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, WithZero.exp (-(d i)) =
      (WithZero.exp (-∑ i ∈ s, d i) : WithZero (Multiplicative ℤ)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← WithZero.exp_add, neg_add]
  have hsum : ∑ i, d i = k := by
    have h := hk
    rw [hAe, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, v_det_eq_one ha ha' ea', v_det_eq_one hb hb' eb,
      Matrix.det_diagonal, map_prod, one_mul, mul_one, Finset.prod_congr rfl fun i _ => v_zpow hϖ (d i), hprod,
      WithZero.exp_inj] at h
    omega
  let f : (Fin n → L) →+ (Fin n → L) := a.vecMulLinear.toAddMonoidHom
  have hfa : ∀ r, f r = r ᵥ* a := fun _ => rfl
  have hf : Function.Surjective f := fun s => ⟨s ᵥ* a', by
    rw [hfa, Matrix.vecMul_vecMul, ea, Matrix.vecMul_one]⟩
  have h1 : intV L n = (boxLat L fun _ => 0).comap f := by
    ext r
    have e : ∀ x : Fin n → L, x ∈ boxLat L (fun _ => 0) ↔ x ∈ intV L n := fun x => by
      rw [mem_boxLat, mem_intV]
      refine forall_congr' fun i => ?_
      rw [mem_ordBall, mem_intL_iff, neg_zero, WithZero.exp_zero]
    rw [AddSubgroup.mem_comap, e, hfa]
    refine ⟨fun h => vecMul_mem_intV ha h, fun h => ?_⟩
    have := vecMul_mem_intV ha' h
    rwa [Matrix.vecMul_vecMul, ea', Matrix.vecMul_one] at this
  have h2 : preLat A = (boxLat L fun i => -d i).comap f := by
    ext r
    rw [AddSubgroup.mem_comap, hfa, hAe]
    exact mem_preLat_iff hϖ hb hb' eb r
  rw [h1, h2, AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf, relIndex_boxLat,
    Finset.prod_congr rfl fun i _ => relIndex_ordBall hU (k := -d i) (K := 0) (by linarith [hd i]),
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  congr 2
  have : ((∑ i, (0 - -d i).toNat : ℕ) : ℤ) = k := by
    rw [Nat.cast_sum, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.toNat_of_nonneg (by linarith [hd i])]
    ring
  exact_mod_cast this
end GlobalTheory.CompanionTheory.InertIndex
