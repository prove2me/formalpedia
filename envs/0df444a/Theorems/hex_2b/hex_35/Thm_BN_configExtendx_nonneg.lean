-- Prove2me | Theorems.hex_2b.hex_35.Thm_BN_configExtendx_nonneg
-- name    : BN.configExtendx_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:42:33.631249+00:00
-- url     : https://prove2.me/theorems/2b355ae9-5462-5d54-b2c7-c83b8a41a483
-- title:
--   BN: config Extendx nonneg
-- statement:
--   The BN construction uses the config Extendx nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L122-L127
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L122-L127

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

theorem BN.configExtendx_nonneg {x : Fin p → ℝ} (hx : ∀ j, 0 ≤ x j) {xstar : ℝ}
    (hxstar : 0 ≤ xstar) : ∀ j : Fin (p + 1), 0 ≤ configExtendx x xstar j := by sorry
