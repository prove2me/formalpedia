-- Prove2me | solution 1 for P2M_BN_isCompletelyPositive_M_Xconfig_of_config__eq_zero_619deeaa3fd2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:40:37.306327+00:00
-- url     : https://prove2.me/submissions/ddb845ce-046f-49b8-96dd-112947313846

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_da.hex_4a.Thm_BN_tendsto_MX_extend_submatrix_configXstar
import Theorems.hex_dc.hex_9c.Thm_BN_isCompletelyPositive_MX_extend_submatrix
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_5a.hex_74.Thm_BN_isClosed_isCompletelyPositive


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
    (hx : ∀ j, 0 ≤ x j) (_hγ : configγ s t ρ x = 0) :
    IsCompletelyPositive (M (Xconfig s t ρ x)) := by
  have hmem :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IsCompletelyPositive
          ((M (Xconfig s t (configExtendρ ρ ε)
              (configExtendx x (configXstar t)))).submatrix
            configIdxEmbed configIdxEmbed) :=
    eventually_of_mem self_mem_nhdsWithin fun ε hε =>
      isCompletelyPositive_MX_extend_submatrix s t ρ x hs ht hmono hρ hx hε
  exact isClosed_isCompletelyPositive.mem_of_tendsto
    (tendsto_MX_extend_submatrix_configXstar s t ρ x) hmem
end BN
