-- Prove2me | Theorems.hex_3c.hex_2f.Thm_BN_continuous_perturbTied_apply
-- name    : BN.continuous_perturbTied_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:36:26.544373+00:00
-- url     : https://prove2.me/theorems/3c2f50b2-748e-5ca9-acbd-5192a7f89c9b
-- title:
--   BN: continuous perturb Tied apply
-- statement:
--   The BN construction uses the continuous perturb Tied apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1015-L1020
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1015-L1020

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

theorem BN.continuous_perturbTied_apply (z : n → Fin 2 → ℝ) (i0 : n) (v : Fin 2 → ℝ)
    (i : n) : Continuous fun ε : ℝ => perturbTied z i0 v ε i := by sorry
