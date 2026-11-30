-- Prove2me | Theorems.hex_2f.hex_e4.Thm_BN_yVec_extend_castSucc
-- name    : BN.yVec_extend_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:42:52.794108+00:00
-- url     : https://prove2.me/theorems/2fe4a99c-505d-5929-9a98-53cb8d754bab
-- title:
--   BN: y Vec extend cast Succ
-- statement:
--   The BN construction uses the y Vec extend cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L179-L182
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L179-L182

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.yVec_extend_castSucc (ρ : Fin p → ℝ) (x : Fin p → ℝ) (ε xstar : ℝ)
    (j : Fin p) :
    yVec (configExtendρ ρ ε) (configExtendx x xstar) j.castSucc = yVec ρ x j := by sorry
