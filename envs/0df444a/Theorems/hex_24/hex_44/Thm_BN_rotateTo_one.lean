-- Prove2me | Theorems.hex_24.hex_44.Thm_BN_rotateTo_one
-- name    : BN.rotateTo_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:57:23.103062+00:00
-- url     : https://prove2.me/theorems/24446ed6-c324-5891-a25a-1451de0a627e
-- title:
--   BN: rotate To one
-- statement:
--   The BN construction uses the rotate To one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L107-L108
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L107-L108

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

theorem BN.rotateTo_one (u x : Fin 2 → ℝ) : rotateTo u x 1 = det2 u x := by sorry
