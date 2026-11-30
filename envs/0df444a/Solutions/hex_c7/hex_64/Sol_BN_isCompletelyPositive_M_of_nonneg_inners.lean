-- Prove2me | solution 1 for BN.isCompletelyPositive_M_of_nonneg_inners
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:29:25.91578+00:00
-- url     : https://prove2.me/submissions/332766c7-39be-4ebe-a443-dec4c73421e5

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_30.hex_87.Thm_BN_exists_nonneg_gram_factor
import Theorems.hex_8b.hex_68.Thm_BN_M_eq_hadamard_of_nonneg
import Theorems.hex_b6.hex_ba.Thm_BN_hadamard_vecMulVec
import Theorems.hex_87.hex_4a.Thm_BN_hadamard_add_self
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_06.hex_0a.Thm_BN_isCompletelyPositive_vecMulVec
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8



set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (z : n → Fin 2 → ℝ)
    (hnn : ∀ i j, 0 ≤ z i ⬝ᵥ z j) :
    IsCompletelyPositive (M (gram z)) := by
  obtain ⟨p, q, hp, hq, hX⟩ := exists_nonneg_gram_factor z hnn
  have hXnn : ∀ i j, 0 ≤ gram z i j := fun i j => hnn i j
  rw [M_eq_hadamard_of_nonneg hXnn, hX, hadamard_add_self, hadamard_vecMulVec,
    hadamard_vecMulVec, hadamard_vecMulVec]
  refine ((isCompletelyPositive_vecMulVec ?_).add
      (isCompletelyPositive_vecMulVec ?_)).add
    ((isCompletelyPositive_vecMulVec ?_).smul (by norm_num : (0 : ℝ) ≤ 2))
  · intro i
    simp [Pi.mul_apply]
    exact mul_nonneg (hp i) (hp i)
  · intro i
    simp [Pi.mul_apply]
    exact mul_nonneg (hq i) (hq i)
  · intro i
    simp [Pi.mul_apply]
    exact mul_nonneg (hp i) (hq i)
end BN
