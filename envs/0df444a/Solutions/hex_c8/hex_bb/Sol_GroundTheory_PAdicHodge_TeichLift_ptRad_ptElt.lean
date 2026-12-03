-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptRad_ptElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:56.0907+00:00
-- url     : https://prove2.me/submissions/7b194ad7-28d2-4a7f-9767-1fc38518b04e

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_17.hex_cc.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_red___ee117558e102
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {c : L} (hc : ‖c‖ ≤ 1) : T.ptRad (T.ptElt hc) = ‖c‖ := by
  show ‖T.coeff (T.ptElt hc : Γ) 0‖ = ‖c‖
  rw [coeff_zero, coe_ptElt, map_sub, red_π, red_teich, zero_sub, norm_neg]
end GroundTheory.PAdicHodge.TeichLift
