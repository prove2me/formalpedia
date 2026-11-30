-- Prove2me | Theorems.hex_07.hex_d5.Thm_BN_det2_rotate90
-- name    : BN.det2_rotate90
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:30:04.363416+00:00
-- url     : https://prove2.me/theorems/07d58b85-d1be-5aa4-869a-aead58833463
-- title:
--   BN: det2 rotate90
-- statement:
--   The BN construction uses the det2 rotate90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L938-L939
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L938-L939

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

theorem BN.det2_rotate90 (u : Fin 2 → ℝ) : det2 u (rotate90 u) = u ⬝ᵥ u := by sorry
