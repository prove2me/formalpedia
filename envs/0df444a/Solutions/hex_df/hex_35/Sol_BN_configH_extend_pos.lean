-- Prove2me | solution 1 for BN.configH_extend_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:00:16.674491+00:00
-- url     : https://prove2.me/submissions/c70e4ad5-a8dc-4ee5-b1d8-128c783b151a

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_c8.hex_00.Thm_BN_configH_extend
import Theorems.hex_ac.hex_de.Thm_BN_configH_nonneg


set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (t : Fin k → ℝ) {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (x : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε) {xstar : ℝ}
    (hxstar : ∀ i, t i < xstar) (i : Fin k) :
    0 < configH t (configExtendρ ρ ε) (configExtendx x xstar) i := by
  rw [configH_extend]
  have hH : 0 ≤ configH t ρ x i := configH_nonneg t hρ x i
  have hdiff : 0 < xstar - t i := sub_pos.mpr (hxstar i)
  have hmax : max (xstar - t i) 0 = xstar - t i := max_eq_left hdiff.le
  have hsq : 0 < (max (xstar - t i) 0) ^ 2 := by
    rw [hmax]
    exact sq_pos_iff.mpr hdiff.ne'
  exact add_pos_of_nonneg_of_pos hH (mul_pos hε hsq)
end BN
