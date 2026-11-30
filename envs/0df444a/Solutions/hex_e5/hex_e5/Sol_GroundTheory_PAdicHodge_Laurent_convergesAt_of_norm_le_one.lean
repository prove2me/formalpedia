-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.convergesAt_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:14:09.146128+00:00
-- url     : https://prove2.me/submissions/2035d4b6-f83d-4ff5-ae3d-41cb6625f1f3

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {b : ℤ → K} {ρ : ℝ} (hsupp : ∀ n, n < 0 → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ConvergesAt b ρ := by
  refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun n => lt_of_lt_of_le he
    (by positivity), fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε hρ1
  refine Filter.eventually_cofinite.2 ((Set.finite_Ico (0 : ℤ) N₀).subset fun n hn => ?_)
  simp only [Set.mem_setOf_eq, not_lt] at hn
  by_contra hcon
  simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hcon
  rcases hcon with h | h
  · rw [hsupp n h, norm_zero, zero_mul] at hn; linarith
  · have h1 : ρ ^ n ≤ ρ ^ (N₀ : ℤ) := zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le h
    rw [zpow_natCast] at h1
    have h2 : ‖b n‖ * ρ ^ n ≤ ρ ^ n := by
      have := zpow_pos hρ0 n
      nlinarith [hb n, norm_nonneg (b n)]
    linarith
end GroundTheory.PAdicHodge.Laurent
