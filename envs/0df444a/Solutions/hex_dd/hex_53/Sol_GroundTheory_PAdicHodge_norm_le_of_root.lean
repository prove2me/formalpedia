-- Prove2me | solution 1 for GroundTheory.PAdicHodge.norm_le_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:40.337769+00:00
-- url     : https://prove2.me/submissions/201ac003-eee7-4aae-aa41-67150820df5b

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Laurent Filter Topology
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) {c b e t : L} (hc : ‖c‖ = 1)
    (h : c * t ^ q - b * t + e = 0) {Y : ℝ} (hY : 0 ≤ Y) (he : ‖e‖ ≤ Y ^ q)
    (hb : ‖b‖ ≤ Y ^ (q - 1)) : ‖t‖ ≤ Y := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have ht0 : 0 < ‖t‖ := hY.trans_lt hlt
  have hq1 : q - 1 ≠ 0 := by omega
  have hpow : Y ^ (q - 1) < ‖t‖ ^ (q - 1) := pow_lt_pow_left₀ hlt hY hq1
  have htq : ‖t‖ ^ q = ‖t‖ ^ (q - 1) * ‖t‖ := by
    rw [← pow_succ]; congr 1; omega
  have h1 : ‖b * t‖ < ‖t‖ ^ q := by
    rw [norm_mul, htq]
    exact mul_lt_mul_of_pos_right (hb.trans_lt hpow) ht0
  have h2 : ‖e‖ < ‖t‖ ^ q := he.trans_lt (pow_lt_pow_left₀ hlt hY (by omega))
  have heq : c * t ^ q = b * t - e := by linear_combination h
  have h3 : ‖c * t ^ q‖ = ‖t‖ ^ q := by rw [norm_mul, hc, one_mul, norm_pow]
  have h4 : ‖b * t - e‖ ≤ max ‖b * t‖ ‖e‖ := by
    have := IsUltrametricDist.norm_add_le_max (b * t) (-e)
    rwa [norm_neg, ← sub_eq_add_neg] at this
  rw [← heq, h3] at h4
  exact absurd h4 (not_le.2 (max_lt h1 h2))
end GroundTheory.PAdicHodge
