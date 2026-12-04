-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_natCast_dvd_sub_of_dvd_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:41:12.540768+00:00
-- url     : https://prove2.me/submissions/e9f917fa-eee3-4476-b2e1-4d6ed6ed25ac

import Mathlib
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Theorems.hex_11.hex_a8.Thm_GroundTheory_PAdicHodge_ACris_exists_prod_range_sub_eq
import Theorems.hex_27.hex_61.Thm_GroundTheory_PAdicHodge_ACris_norm_intCast_eq_one
import Theorems.hex_a9.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_dvd_iff_norm_le
import Theorems.hex_10.hex_61.Thm_P2M_GroundTheory_PAdicHodge_ACris_natCast_p_ne_zero__c3333374eb57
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
theorem _root_.solution {v : 𝒪} (hv : (p : 𝒪) ∣ v ^ p - v) :
    ∃ a : ℕ, a < p ∧ (p : 𝒪) ∣ v - a := by
  obtain ⟨g, hg⟩ := exists_prod_range_sub_eq v
  have hprod : (p : 𝒪) ∣ ∏ a ∈ Finset.range p, (v - (a : 𝒪)) := by
    rw [hg]
    exact dvd_add hv (dvd_mul_right _ _)
  rw [dvd_iff_norm_le natCast_p_ne_zero'] at hprod
  have hnp : ‖((p : 𝒪) : ℂ_[p])‖ < 1 := by
    simpa using norm_natCast_p_lt_one (p := p)
  simp only [SubmonoidClass.coe_finsetProd, norm_prod] at hprod
  have hle : ∀ a : ℕ, ‖((v - (a : 𝒪) : 𝒪) : ℂ_[p])‖ ≤ 1 := fun a => mem_normInteger.1 (v - a).2
  by_cases hex : ∃ a ∈ Finset.range p, ‖((v - (a : 𝒪) : 𝒪) : ℂ_[p])‖ < 1
  · obtain ⟨a, ha, hlt⟩ := hex
    refine ⟨a, Finset.mem_range.1 ha, ?_⟩
    rw [dvd_iff_norm_le natCast_p_ne_zero']
    rw [Finset.prod_eq_single_of_mem a ha] at hprod
    · exact hprod
    · intro b hb hba
      have hab : ‖(((a : ℤ) - b : ℤ) : ℂ_[p])‖ = 1 := norm_intCast_eq_one (by omega)
        (by have := Finset.mem_range.1 ha; have := Finset.mem_range.1 hb; omega)
      have e : ((v - (b : 𝒪) : 𝒪) : ℂ_[p]) = ((v - (a : 𝒪) : 𝒪) : ℂ_[p]) +
          (((a : ℤ) - b : ℤ) : ℂ_[p]) := by push_cast; ring
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hab]; exact hlt.ne),
        hab, max_eq_right hlt.le]
  · push Not at hex
    have h1 : ∏ a ∈ Finset.range p, ‖((v - (a : 𝒪) : 𝒪) : ℂ_[p])‖ = 1 :=
      Finset.prod_eq_one fun a ha => le_antisymm (hle a) (hex a ha)
    rw [h1] at hprod
    exact absurd hprod (not_le.2 hnp)
end GroundTheory.PAdicHodge.ACris
