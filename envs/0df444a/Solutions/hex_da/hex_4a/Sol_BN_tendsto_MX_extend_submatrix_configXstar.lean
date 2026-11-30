-- Prove2me | solution 1 for BN.tendsto_MX_extend_submatrix_configXstar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:34:13.410803+00:00
-- url     : https://prove2.me/submissions/92a58084-ff84-470c-807b-f307f962e43f

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_e0.hex_9a.Thm_BN_tendsto_MX_extend_submatrix
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (s t : Fin k → ℝ)
    (ρ x : Fin p → ℝ) :
    Tendsto (fun ε : ℝ =>
        (M (Xconfig s t (configExtendρ ρ ε)
            (configExtendx x (configXstar t)))).submatrix
          configIdxEmbed configIdxEmbed)
      (𝓝[>] 0) (𝓝 (M (Xconfig s t ρ x))) :=
  tendsto_MX_extend_submatrix s t ρ x (configXstar t)
end BN
