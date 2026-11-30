-- Prove2me | solution 1 for BN.isCompletelyPositive_MX_extend_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:27:45.775635+00:00
-- url     : https://prove2.me/submissions/6346250b-fa82-47da-9834-c7d7dc83397a

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_de.hex_87.Thm_BN_isCompletelyPositive_MX_extend
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [NeZero k]
    (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) {ε : ℝ} (hε : 0 < ε) :
    IsCompletelyPositive
      ((M (Xconfig s t (configExtendρ ρ ε)
          (configExtendx x (configXstar t)))).submatrix
        configIdxEmbed configIdxEmbed) :=
  (isCompletelyPositive_MX_extend s t ρ x hs ht hmono hρ hx hε).submatrix
    configIdxEmbed
end BN
