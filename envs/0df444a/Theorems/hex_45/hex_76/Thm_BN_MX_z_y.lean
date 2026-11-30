-- Prove2me | Theorems.hex_45.hex_76.Thm_BN_MX_z_y
-- name    : BN.MX_z_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:17.83494+00:00
-- url     : https://prove2.me/theorems/4576f1e8-30ee-599a-b0a7-6becf80fe3d5
-- title:
--   BN: MX z y
-- statement:
--   `M_{iȳ} = sᵢ ρⱼ (tᵢ - xⱼ)₊²`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L410-L426
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L410-L426

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.MX_z_y (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) (i : Fin k) (j : Fin p) :
    M (Xconfig s t ρ x) (idxZ i) (idxY j) =
      s i * ρ j * (max (t i - x j) 0) ^ 2 := by sorry
