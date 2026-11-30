-- Prove2me | solution 1 for BN.isCompletelyPositive_MX_extend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:20:42.700612+00:00
-- url     : https://prove2.me/submissions/e15a6472-8cd6-49de-a248-d5c705a01e8f

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_b8.hex_d2.Thm_BN_configXstar_nonneg
import Theorems.hex_de.hex_e2.Thm_P2M_BN_configExtend__pos_2b16acbaff0d
import Theorems.hex_2b.hex_35.Thm_BN_configExtendx_nonneg
import Theorems.hex_9b.hex_38.Thm_P2M_BN_config__extend_configXstar_pos_4b081c899dcb
import Theorems.hex_a2.hex_3b.Thm_BN_isCompletelyPositive_M_Xconfig


set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [NeZero k] (s t : Fin k → ℝ)
    (ρ x : Fin p → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    {ε : ℝ} (hε : 0 < ε) :
    IsCompletelyPositive
      (M (Xconfig s t (configExtendρ ρ ε)
          (configExtendx x (configXstar t)))) :=
  isCompletelyPositive_M_Xconfig s t
    (configExtendρ ρ ε) (configExtendx x (configXstar t))
    hs ht hmono (configExtendρ_pos hρ hε)
    (configExtendx_nonneg hx (configXstar_nonneg ht))
    (configγ_extend_configXstar_pos s t hρ x hs hε)
end BN
