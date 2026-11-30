-- Prove2me | solution 1 for BN.MX_z_z_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:54:31.896519+00:00
-- url     : https://prove2.me/submissions/814a8afe-1c50-40a4-9aa6-ca9728376bf7

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_e2.hex_a3.Thm_BN_idxZ_val
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
import Theorems.hex_e4.hex_aa.Thm_BN_Xconfig_z_z
import Theorems.hex_02.hex_67.Thm_BN_Xconfig_z_z_pos
import Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply


attribute [local simp] BN.z0_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.zVec_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.yVec_one

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) {i h : Fin k}
    (hih : i ≠ h) :
    M (Xconfig s t ρ x) (idxZ i) (idxZ h) =
      s i * s h * (1 + t i * t h) ^ 2 := by
  have hidx : (idxZ (p := p) i) ≠ idxZ h := by
    intro hEq
    have hval := congrArg Fin.val hEq
    simp [idxZ_val] at hval
    exact hih (Fin.ext hval)
  rw [M_apply_of_ne _ (Xconfig_isSymm s t ρ x) hidx]
  rw [posPart_apply, Xconfig_z_z]
  have hpos : 0 ≤ Real.sqrt (s i) * Real.sqrt (s h) * (1 + t i * t h) := by
    have := Xconfig_z_z_pos s t ρ x hs ht i h
    rw [Xconfig_z_z] at this
    exact this.le
  rw [max_eq_left hpos, mul_pow, mul_pow, Real.sq_sqrt (hs i).le, Real.sq_sqrt (hs h).le]
end BN
