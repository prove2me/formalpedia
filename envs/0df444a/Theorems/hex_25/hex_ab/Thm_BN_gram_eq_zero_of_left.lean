-- Prove2me | Theorems.hex_25.hex_ab.Thm_BN_gram_eq_zero_of_left
-- name    : BN.gram_eq_zero_of_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:05:10.916679+00:00
-- url     : https://prove2.me/theorems/25abb0cb-7c64-595b-8fe3-2cfbbcf76214
-- title:
--   BN: gram eq zero of left
-- statement:
--   The BN construction uses the gram eq zero of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L302-L304
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L302-L304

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

theorem BN.gram_eq_zero_of_left {z : n → Fin 2 → ℝ} {i : n} (hi : z i = 0) (j : n) :
    gram z i j = 0 := by sorry
