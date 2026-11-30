-- Prove2me | Theorems.hex_02.hex_60.Thm_BN_det2_rotate90_of_unit
-- name    : BN.det2_rotate90_of_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:31:01.918153+00:00
-- url     : https://prove2.me/theorems/0260627f-6e3a-5568-8a7c-4b9a266c106a
-- title:
--   BN: det2 rotate90 of unit
-- statement:
--   The BN construction uses the det2 rotate90 of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L941-L943
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L941-L943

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

theorem BN.det2_rotate90_of_unit {u : Fin 2 → ℝ} (hu : u ⬝ᵥ u = 1) :
    det2 u (rotate90 u) = 1 := by sorry
