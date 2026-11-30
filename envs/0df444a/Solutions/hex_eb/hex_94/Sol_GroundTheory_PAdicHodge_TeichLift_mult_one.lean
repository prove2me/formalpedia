-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mult_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:20.580143+00:00
-- url     : https://prove2.me/submissions/82e2d2d7-4c68-432c-83f4-ec8cbc0dab6e

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Theorems.hex_d4.hex_af.Thm_GroundTheory_PAdicHodge_TeichLift_idx_coe
import Theorems.hex_f7.hex_7a.Thm_GroundTheory_PAdicHodge_TeichLift_idx_single_zero_one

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) : T.mult (1 : T.RobbaExt ρ0) ρ = 0 := by
  have h1 : ((1 : T.Econ ρ0) : T.RobbaExt ρ0) ≠ 0 := by
    rw [Completion.coe_one]; exact one_ne_zero
  obtain ⟨hl, hh⟩ := T.idx_coe h1 h
  rw [Completion.coe_one] at hl hh
  have hc : T.coeffB ((1 : T.Econ ρ0) : T.B) = Pi.single 0 1 := by
    show T.coeffB 1 = _
    rw [← map_one (algebraMap Γ T.B), coeffB_algebraMap, zcoeff_one]
  rw [mult, hl, hh, hc, (idx_single_zero_one h.1).1, (idx_single_zero_one h.1).2, sub_self]
end GroundTheory.PAdicHodge.TeichLift
