-- Prove2me | Theorems.hex_1b.hex_7d.Thm_BN_MX_z_z
-- name    : BN.MX_z_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:34:29.163065+00:00
-- url     : https://prove2.me/theorems/1b7d95a3-37ac-5bda-87fd-4702144020cd
-- title:
--   BN: MX z z
-- statement:
--   Combined `z`-block formula, including the Kronecker term.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L509-L516
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L509-L516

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

theorem BN.MX_z_z (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (i h : Fin k) :
    M (Xconfig s t ρ x) (idxZ i) (idxZ h) =
      s i * s h * (1 + t i * t h) ^ 2 +
        (if i = h then s i * configD t ρ x i else 0) := by sorry
