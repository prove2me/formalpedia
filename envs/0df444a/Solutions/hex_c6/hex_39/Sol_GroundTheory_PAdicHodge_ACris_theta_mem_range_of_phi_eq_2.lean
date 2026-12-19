-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.theta_mem_range_of_phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T23:48:46.987262+00:00
-- url     : https://prove2.me/submissions/b55a996b-8709-4b8a-ba0a-a865228621a3

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Theorems.hex_a9.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_dvd_iff_norm_le
import Theorems.hex_10.hex_61.Thm_P2M_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero__c3333374eb57
import Theorems.hex_84.hex_76.Thm_GroundTheory_PAdicHodge_ACris_exists_int_dvd_sub
import Theorems.hex_ee.hex_41.Thm_GroundTheory_PAdicHodge_ACris_isClosed_range_algebraMap_padic
import Theorems.hex_e7.hex_b1.Thm_GroundTheory_PAdicHodge_ACris_exists_theta_eq_sum_of_phi_iterate
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_f5.hex_08.Thm_GroundTheory_PAdicHodge_norm_natCast_p_lt_one
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y : ACris ℂ_[p] p} (hy : phi ℂ_[p] p y = y) :
    ∃ q : ℚ_[p], ((theta ℂ_[p] p y : 𝒪) : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] q := by
  have happrox : ∀ m : ℕ, ∃ z : ℤ,
      ‖((theta ℂ_[p] p y : 𝒪) : ℂ_[p]) - (z : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by simpa using mem_normInteger.1 (theta ℂ_[p] p y).2⟩
    obtain ⟨c, hc⟩ := exists_theta_eq_sum_of_phi_iterate (N := 1) le_rfl
      (by rw [Function.iterate_one]; exact hy) hm
    obtain ⟨z, hz⟩ := exists_int_dvd_sub m (theta ℂ_[p] p y) ⟨c, fun k => by
      obtain ⟨e, he⟩ := hc k
      refine ⟨e, Subtype.ext ?_⟩
      simp only [one_mul] at he
      push_cast
      rw [he]
      ring⟩
    refine ⟨z, ?_⟩
    have h := (dvd_iff_norm_le (pow_ne_zero m natCast_p_ne_zero')).1 hz
    simpa using h
  have hmem : ((theta ℂ_[p] p y : 𝒪) : ℂ_[p]) ∈ closure (Set.range (algebraMap ℚ_[p] ℂ_[p])) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (norm_natCast_p_lt_one (p := p))
    obtain ⟨z, hz⟩ := happrox m
    refine ⟨algebraMap ℚ_[p] ℂ_[p] z, ⟨z, rfl⟩, ?_⟩
    rw [dist_eq_norm, map_intCast]
    exact hz.trans_lt hm
  rw [isClosed_range_algebraMap_padic.closure_eq] at hmem
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, hq.symm⟩
end GroundTheory.PAdicHodge.ACris
