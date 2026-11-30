-- Prove2me | solution 1 for LateralTheory.E.LeafRoofPf.LeafRoof_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:35:08.217253+00:00
-- url     : https://prove2.me/submissions/56db9557-b398-437f-b6d9-cf65cf7b46ce

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
import Theorems.hex_83.hex_ba.Thm_LateralTheory_E_LeafRoofPf_qiso_of
import Theorems.hex_e4.hex_ee.Thm_LateralTheory_E_LeafRoofPf_kerC_of
import Theorems.hex_2a.hex_62.Thm_LateralTheory_E_LeafRoofPf_map_varIdeal
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_2b.hex_42.Thm_LateralTheory_E_t_E6Cut_map_varIdeal
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofPf
namespace LateralTheory.E.LeafRoofPf
theorem _root_.solution (h1 : LeafRoofEt) : LeafRoof := by
  intro d C B _ _ φ hφ
  obtain ⟨P, _, a, b, m, g, ha, hb, hab, hma, hmb, hg, hk⟩ := h1 d φ hφ
  have hu : IsUnit (m g) := by rw [hg]; exact isUnit_one
  let h : Localization.Away g →+* (B ⧸ varIdeal φ) := IsLocalization.Away.lift g hu
  have hh : ∀ x, h (algebraMap P (Localization.Away g) x) = m x := fun x =>
    IsLocalization.Away.lift_eq g hu x
  have hJ : ∀ w : Localization.Away g, h w = 0 →
      w ∈ (Ideal.span (Set.range fun j => b (MvPolynomial.X j))).map (algebraMap P (Localization.Away g)) := by
    intro w hw
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) w
    have hy : m y = 0 := by
      have := (IsLocalization.lift_mk'_spec (M := Submonoid.powers g) (S := Localization.Away g) _ y 0 s).mp hw
      simpa using this
    obtain ⟨n, hn⟩ := hk y hy
    have hm := Ideal.mem_map_of_mem (algebraMap P (Localization.Away g)) hn
    have hunit : IsUnit (algebraMap P (Localization.Away g) (g ^ n * s)) := by
      rw [map_mul]
      exact (IsLocalization.map_units _ (⟨g ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers g) n⟩ : Submonoid.powers g)).mul (IsLocalization.map_units _ s)
    rw [← Ideal.mul_unit_mem_iff_mem _ hunit]
    have e : IsLocalization.mk' (Localization.Away g) y s * algebraMap P _ (g ^ n * s) =
        algebraMap P _ (g ^ n * y) := by
      rw [map_mul, map_mul, mul_comm (algebraMap P _ (g ^ n)), ← mul_assoc, IsLocalization.mk'_spec, mul_comm]
    rw [e]; exact hm
  have hloc : (algebraMap P (Localization.Away g)).Etale := by
    rw [RingHom.etale_algebraMap]; exact Algebra.Etale.of_isLocalizationAway g
  refine ⟨B ⧸ varIdeal φ, Localization.Away g, inferInstance, inferInstance, Ideal.Quotient.mk _,
    (algebraMap P _).comp a, (algebraMap P _).comp b,
    RingHom.Etale.stableUnderComposition _ _ ha hloc, RingHom.Etale.stableUnderComposition _ _ hb hloc,
    fun j => by simp [hab], ?_, ?_⟩
  · apply qiso_of _ _ h
    · intro x
      rw [RingHom.comp_apply, hh, ← RingHom.comp_apply, hma, Ideal.Quotient.eq_zero_iff_mem]
    · intro w
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (h w)
      exact ⟨x, by rw [RingHom.comp_apply, hh, ← RingHom.comp_apply, hma, hx]⟩
    · intro w hw
      have := hJ w hw
      convert this using 1
      rw [map_varIdeal, Ideal.map_span, ← Set.range_comp]
      congr 1; ext j; simp [hab]
  · apply qiso_of _ _ h
    · intro p
      rw [RingHom.comp_apply, hh, ← RingHom.comp_apply, hmb]
      refine ⟨kerC_of d _ p, fun hp => ?_⟩
      have hle : varIdeal (RingHom.id (MvPolynomial (Fin d) (B ⧸ varIdeal φ))) ≤
          RingHom.ker (MvPolynomial.constantCoeff (R := B ⧸ varIdeal φ) (σ := Fin d)) := by
        exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; simp)
      exact hle hp
    · intro w
      exact ⟨MvPolynomial.C (h w), by rw [RingHom.comp_apply, hh, ← RingHom.comp_apply, hmb]; simp⟩
    · intro w hw
      have := hJ w hw
      convert this using 1
      rw [map_varIdeal, Ideal.map_span, ← Set.range_comp]
      rfl
end LateralTheory.E.LeafRoofPf
