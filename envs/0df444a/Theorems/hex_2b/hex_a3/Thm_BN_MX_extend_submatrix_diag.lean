-- Prove2me | Theorems.hex_2b.hex_a3.Thm_BN_MX_extend_submatrix_diag
-- name    : BN.MX_extend_submatrix_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:33:11.885034+00:00
-- url     : https://prove2.me/theorems/2ba3ff63-38be-5b89-be86-d27dd6f1eac9
-- title:
--   BN: MX extend submatrix diag
-- statement:
--   For `ε > 0` the extra diagonal term is `ε` times a constant (hence `O(ε)`).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L335-L359
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L335-L359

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

theorem BN.MX_extend_submatrix_diag (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {ε : ℝ} (hε : 0 < ε) (xstar : ℝ) (α : ConfigIdx k p) :
    M (Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar))
        (configIdxEmbed α) (configIdxEmbed α) =
      M (Xconfig s t ρ x) α α +
        if configVec s t ρ x α 0 * xstar + configVec s t ρ x α 1 < 0 then
          ε * (configVec s t ρ x α 0 * xstar + configVec s t ρ x α 1) ^ 2
        else 0 := by sorry
