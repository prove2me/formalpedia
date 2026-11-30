-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.tendsto_approx_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:45.713012+00:00
-- url     : https://prove2.me/submissions/78e1ccc3-ad80-4336-a67c-153c4560eb2d

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (C' : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun j : ℕ => max (1 / ((j : ℝ) + 2)) (C' * (((ρ1 : ℝ) / ((j : ℝ) + 2)) / ρ)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) this
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : Tendsto (fun j : ℕ => C' * (((ρ1 : ℝ) / ((j : ℝ) + 2)) / ρ)) atTop (𝓝 0) := by
    have : (fun j : ℕ => C' * (((ρ1 : ℝ) / ((j : ℝ) + 2)) / ρ)) =
        fun j : ℕ => (C' * (ρ1 : ℝ) / ρ) * (1 / ((j : ℝ) + 2)) := by
      funext j; field_simp
    rw [this]
    simpa using h1.const_mul (C' * (ρ1 : ℝ) / ρ)
  simpa using h1.max h2
end GroundTheory.PAdicHodge.TeichLift
