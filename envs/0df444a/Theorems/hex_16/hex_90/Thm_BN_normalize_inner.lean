-- Prove2me | Theorems.hex_16.hex_90.Thm_BN_normalize_inner
-- name    : BN.normalize_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:37:16.456311+00:00
-- url     : https://prove2.me/theorems/16908d57-e5bd-5eef-a1de-6ff548acffe2
-- title:
--   BN: normalize inner
-- statement:
--   The BN construction uses the normalize inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L71-L77
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L71-L77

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

theorem BN.normalize_inner {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    normalize w ⬝ᵥ normalize w = 1 := by sorry
