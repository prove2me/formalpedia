-- Prove2me | Theorems.hex_1d.hex_78.Thm_BN_Xconfig_extend_submatrix
-- name    : BN.Xconfig_extend_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:00:12.177352+00:00
-- url     : https://prove2.me/theorems/1d786f05-2c03-4daa-b868-925bd56d7a91
-- title:
--   BN: Xconfig extend submatrix
-- statement:
--   The Gram matrix among original indices is independent of `ε`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L199-L204
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L199-L204

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.Xconfig_extend_submatrix (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (ε xstar : ℝ) :
    (Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar)).submatrix
        configIdxEmbed configIdxEmbed =
      Xconfig s t ρ x := by sorry
