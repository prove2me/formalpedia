-- Prove2me | Theorems.hex_05.hex_de.Thm_BN_MX_z0_z
-- name    : BN.MX_z0_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:04.663224+00:00
-- url     : https://prove2.me/theorems/05de6b2c-4ebf-5efd-9cf6-6f1fa04053e5
-- title:
--   BN: MX z0 z
-- statement:
--   `M_{0i} = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L376-L380
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L376-L380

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

theorem BN.MX_z0_z (i : Fin k) :
    M (Xconfig s t ρ x) idxZ0 (idxZ i) = 0 := by sorry
