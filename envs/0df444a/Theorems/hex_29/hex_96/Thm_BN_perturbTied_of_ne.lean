-- Prove2me | Theorems.hex_29.hex_96.Thm_BN_perturbTied_of_ne
-- name    : BN.perturbTied_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:35:10.583611+00:00
-- url     : https://prove2.me/theorems/29968664-0cd1-56c0-a8f5-a827222c1c28
-- title:
--   BN: perturb Tied of ne
-- statement:
--   The BN construction uses the perturb Tied of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1005-L1008
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1005-L1008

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

theorem BN.perturbTied_of_ne (z : n → Fin 2 → ℝ) {i0 i : n} (hi : i ≠ i0)
    (v : Fin 2 → ℝ) (ε : ℝ) :
    perturbTied z i0 v ε i = z i + ε • v := by sorry
