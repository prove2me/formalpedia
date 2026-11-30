-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.sum_mult_breaksR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:29:27.450317+00:00
-- url     : https://prove2.me/submissions/5776dbfa-ce2f-4168-a8a7-0b0320324c45

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Theorems.hex_40.hex_fd.Thm_GroundTheory_PAdicHodge_Laurent_sum_slopeMult_breaks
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < ρ0) :
    ∑ ρ ∈ (T.breaksR_finite hx ha hab hb).toFinset, T.mult x ρ = T.highIdx x b - T.lowIdx x a := by
  obtain ⟨c, hc0, hc⟩ := T.exists_approx_interval hx ha hab hb
  have hA := T.convergesAt_rad ρ0 c ⟨a, ha, hab.trans hb.le⟩
  have hB := T.convergesAt_rad ρ0 c ⟨b, ha.trans_le hab, hb.le⟩
  have hset : (T.breaksR_finite hx ha hab hb).toFinset = (breaks_finite ha hab hA hB hc0).toFinset := by
    ext ρ
    simp only [Set.Finite.mem_toFinset, breaksR, breaks, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hρ, hlt⟩; rw [(hc ρ hρ).1, (hc ρ hρ).2] at hlt; exact ⟨hρ, hlt⟩
    · rintro ⟨hρ, hlt⟩; rw [← (hc ρ hρ).1, ← (hc ρ hρ).2] at hlt; exact ⟨hρ, hlt⟩
  rw [hset, (hc b ⟨hab, le_rfl⟩).2, (hc a ⟨le_rfl, hab⟩).1, ← sum_slopeMult_breaks ha hab hA hB hc0]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ' : ρ ∈ Set.Icc a b := by
    simp only [Set.Finite.mem_toFinset, breaks, Set.mem_setOf_eq] at hρ; exact hρ.1
  rw [mult, (hc ρ hρ').1, (hc ρ hρ').2, slopeMult]
end GroundTheory.PAdicHodge.TeichLift
