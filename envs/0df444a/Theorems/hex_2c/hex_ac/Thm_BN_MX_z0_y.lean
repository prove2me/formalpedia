-- Prove2me | Theorems.hex_2c.hex_ac.Thm_BN_MX_z0_y
-- name    : BN.MX_z0_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:18.073329+00:00
-- url     : https://prove2.me/theorems/2cac1008-cc63-5b5b-be1b-9c3ef6b71d11
-- title:
--   BN: MX z0 y
-- statement:
--   `M_{0ȳ} = ρⱼ xⱼ²`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L383-L389
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L383-L389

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

theorem BN.MX_z0_y (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (j : Fin p) :
    M (Xconfig s t ρ x) idxZ0 (idxY j) = ρ j * x j ^ 2 := by sorry
