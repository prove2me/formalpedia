-- Prove2me | Theorems.hex_24.hex_26.Thm_BN_eq_yVec_coords
-- name    : BN.eq_yVec_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:19:50.58079+00:00
-- url     : https://prove2.me/theorems/2426606a-be3d-59fd-a8c4-a68c59570699
-- title:
--   BN: eq y Vec coords
-- statement:
--   The BN construction uses the eq y Vec coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L594-L602
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L594-L602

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

theorem BN.eq_yVec_coords {p : ℕ} (ρ x : Fin p → ℝ) (j : Fin p) {v : Fin 2 → ℝ}
    (h1 : 0 < v 1) (hρ : ρ j = v 1 ^ 2) (hx : x j = v 0 / v 1) :
    v = yVec ρ x j := by sorry
