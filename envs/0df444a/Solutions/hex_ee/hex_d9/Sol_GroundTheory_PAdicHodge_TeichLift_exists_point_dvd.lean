-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_point_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:39:06.827557+00:00
-- url     : https://prove2.me/submissions/88dbdf9f-07e9-45aa-88b1-722137420b3b

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_15.hex_77.Thm_GroundTheory_PAdicHodge_TeichLift_exists_start_point
import Theorems.hex_6c.hex_c2.Thm_GroundTheory_PAdicHodge_TeichLift_exists_zero_of_goodPt
import Theorems.hex_03.hex_14.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_ptElt
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff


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
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
variable [IsAlgClosed L] [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} (hx : x ≠ 0) {r : ℝ}
    (hr0 : 0 < r) (hrρ : r < ρ0) (hm : 1 ≤ T.mult x r) :
    ∃ (ξ : T.int) (hξ : T.IsPrimOne ξ), T.ptRad ξ = r ∧ ∃ y, x = T.ξExt ξ ρ0 * y := by
  obtain ⟨c, hc0, hc1, hrad, hlt⟩ := T.exists_start_point hx ⟨hr0, hrρ⟩ hm
  obtain ⟨η, hη, hrad', hval⟩ := T.exists_zero_of_goodPt ⟨hr0, hrρ⟩ hx hm
    ⟨T.ptElt hc1.le, T.isPrimOne_ptElt hc0 hc1, hrad, hlt⟩
  obtain ⟨y, hy⟩ := (T.ptEval_eq_zero_iff hη _ x).1 hval
  exact ⟨η, hη, hrad', y, hy⟩
end GroundTheory.PAdicHodge.TeichLift
