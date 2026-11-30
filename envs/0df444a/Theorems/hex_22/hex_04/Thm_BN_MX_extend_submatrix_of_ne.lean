-- Prove2me | Theorems.hex_22.hex_04.Thm_BN_MX_extend_submatrix_of_ne
-- name    : BN.MX_extend_submatrix_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:32:22.80126+00:00
-- url     : https://prove2.me/theorems/220497c0-ec90-5f31-a5ef-eb2bf8cc6308
-- title:
--   BN: MX extend submatrix of ne
-- statement:
--   Off-diagonals of `M` among original indices ignore the new vertex.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L275-L284
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L275-L284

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

theorem BN.MX_extend_submatrix_of_ne (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (ε xstar : ℝ) {α β : ConfigIdx k p} (hne : α ≠ β) :
    M (Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar))
        (configIdxEmbed α) (configIdxEmbed β) =
      M (Xconfig s t ρ x) α β := by sorry
