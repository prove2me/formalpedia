-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_movePt_9dc736f8e6bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:45:45.288158+00:00
-- url     : https://prove2.me/submissions/df6bf017-36c3-4d60-8c6a-7fd28671338c

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Theorems.hex_c2.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe_algebraMap
import Theorems.hex_ae.hex_1d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {s : L} (hs : ‖s‖ < T.ptRad ξ) {ρ0 : Set.Ioo (0 : ℝ) 1}
    (hr : T.ptRad (T.movePt hξ hs) ≤ ρ0) :
    T.ptEval (T.isPrimOne_movePt hξ hs) hr (T.ξExt ξ ρ0) = T.ptSharp (T.isPrimOne_movePt hξ hs) s := by
  set hη := T.isPrimOne_movePt hξ hs
  rw [ξExt, T.ptEval_coe_algebraMap hη hr]
  have hr0 := T.ptRad_pos' hη
  have hr1 := T.ptRad_lt_one' hη
  have e : (ξ : Γ) = (T.movePt hξ hs : Γ) + T.teich s := by rw [coe_movePt]; ring
  rw [e, T.ptE_add hη (T.convergesAt_of_mem_int (T.movePt hξ hs).2 hr0 hr1) (T.convergesAt_teich s _),
    T.ptE_ξ hη, ptE_teich, zero_add]
end GroundTheory.PAdicHodge.TeichLift
