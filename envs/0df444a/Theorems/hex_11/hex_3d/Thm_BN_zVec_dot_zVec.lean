-- Prove2me | Theorems.hex_11.hex_3d.Thm_BN_zVec_dot_zVec
-- name    : BN.zVec_dot_zVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:01.807789+00:00
-- url     : https://prove2.me/theorems/113d09a7-bd8f-58e0-b085-365203dc6ac2
-- title:
--   BN: z Vec dot z Vec
-- statement:
--   The BN construction uses the z Vec dot z Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L195-L199
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L195-L199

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

theorem BN.zVec_dot_zVec (s t : Fin k → ℝ) (i h : Fin k) :
    zVec s t i ⬝ᵥ zVec s t h =
      Real.sqrt (s i) * Real.sqrt (s h) * (1 + t i * t h) := by sorry
