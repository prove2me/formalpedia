-- Prove2me | solution 1 for BN.MX_z0_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:24:03.951146+00:00
-- url     : https://prove2.me/submissions/817f2949-a955-4f43-b96d-218afc326a8f

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_05.hex_de.Thm_BN_MX_z0_z
import Theorems.hex_2c.hex_ac.Thm_BN_MX_z0_y
import Theorems.hex_7d.hex_25.Thm_BN_MX_z0_z0_pos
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    (α : ConfigIdx k p) :
    0 ≤ M (Xconfig s t ρ x) idxZ0 α := by
  rw [← (configIdxEquiv k p).symm_apply_apply α]
  rcases configIdxEquiv k p α with o | j
  · rcases o with _ | i
    · simpa [idxZ0] using (MX_z0_z0_pos s t ρ x hs hx).le
    · simpa [idxZ] using (MX_z0_z s t ρ x i).symm.le
  · change 0 ≤ M (Xconfig s t ρ x) idxZ0 (idxY j)
    rw [MX_z0_y s t ρ x hρ hx]
    exact mul_nonneg (hρ j).le (sq_nonneg _)
end BN
