-- Prove2me | Theorems.hex_2f.hex_fb.Thm_BN_euclid_rotate90_of_unit
-- name    : BN.euclid_rotate90_of_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:34:32.287667+00:00
-- url     : https://prove2.me/theorems/2ffb126b-498f-5089-9f5b-26aaa3caeb33
-- title:
--   BN: euclid rotate90 of unit
-- statement:
--   The BN construction uses the euclid rotate90 of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L949-L951
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L949-L951

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000

theorem BN.euclid_rotate90_of_unit {u : Fin 2 → ℝ} (hu : u ⬝ᵥ u = 1) :
    euclid (rotate90 u) = 1 := by sorry
