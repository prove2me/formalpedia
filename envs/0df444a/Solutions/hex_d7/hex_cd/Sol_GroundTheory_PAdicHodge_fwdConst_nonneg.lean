-- Prove2me | solution 1 for GroundTheory.PAdicHodge.fwdConst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:54:37.636054+00:00
-- url     : https://prove2.me/submissions/28a10176-6b52-4a88-87fd-901c66b1e480

import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) (c : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) :
    0 ≤ fwdConst q c ρ  := by
  unfold fwdConst
  exact Real.iSup_nonneg (fun k => mul_nonneg (zpow_nonneg hρ0.le _) (pow_nonneg (by norm_num) _))

