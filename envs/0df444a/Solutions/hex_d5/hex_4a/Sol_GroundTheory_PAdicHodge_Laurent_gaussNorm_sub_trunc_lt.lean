-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_sub_trunc_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:59.747154+00:00
-- url     : https://prove2.me/submissions/316c2160-c84d-46d9-ba07-7bac4b2c5b97

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Theorems.hex_57.hex_35.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_exists_eq_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos
import Theorems.hex_d1.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_zero
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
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
theorem _root_.solution {ρ : ℝ} {f : ℤ → K} {L H : ℤ} (hρ : 0 < ρ) (h : ConvergesAt f ρ)
    (hf : f ≠ 0) (hout : ∀ n, n ∉ Set.Icc L H → ‖f n‖ * ρ ^ n < gaussNorm f ρ) :
    gaussNorm (f - trunc f (Set.Icc L H)) ρ < gaussNorm f ρ := by
  have hF := gaussNorm_pos hρ h hf
  have hc : ConvergesAt (f - trunc f (Set.Icc L H)) ρ := h.sub hρ (h.trunc hρ _)
  by_cases h0 : f - trunc f (Set.Icc L H) = 0
  · rw [h0, gaussNorm_zero]; exact hF
  obtain ⟨n, hn⟩ := hc.exists_eq_gaussNorm hρ h0
  rw [← hn]
  by_cases hm : n ∈ Set.Icc L H
  · simp [trunc, Set.indicator_of_mem hm] ; exact hF
  · simp only [Pi.sub_apply, trunc, Set.indicator_of_notMem hm, sub_zero]; exact hout n hm
end GroundTheory.PAdicHodge.Laurent
