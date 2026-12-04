-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_divAbove_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:04:39.255038+00:00
-- url     : https://prove2.me/submissions/4a0c0381-77a6-4e84-8c5d-edb61238deb8

import Mathlib
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
import Definitions.hex_d6.hex_20.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ValuationTransport
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Theorems.hex_bf.hex_ff.Thm_GroundTheory_ProfCoh_divAbove_apply
import Theorems.hex_f7.hex_8e.Thm_GroundTheory_Global_Kummer_isUnramifiedIn_of_pow_eq
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_1f.hex_7f.Thm_GroundTheory_ProfCoh_adjoin_gen_eq_top
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_80.hex_2c.Thm_GroundTheory_ProfCoh_divS_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_22.hex_91.Thm_GroundTheory_ProfCoh_liesOver_iff_eq_underPlace
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_1b.hex_72.Thm_GroundTheory_ProfCoh_sUnitsInvariantsEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_43.hex_f0.Thm_GroundTheory_ProfCoh_valuation_algebraMap_of_isUnramifiedAt
import Theorems.hex_5c.hex_7e.Thm_GroundTheory_ProfCoh_valuation_eq_exp_neg_ordAt
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.sUnitsInvariantsEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  [IsSepClosed Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution {N : ℕ} (hN : N ≠ 0) (hNS : ∀ v ∉ S, ((N : ℕ) : 𝓞 F) ∉ v.asIdeal)
    (D : sDivisor S) (a : Fˣ) (ha : divS S (Additive.ofMul a) = N • D) :
    ∃ x : sInvariantSubgroup Ω S, divAbove S (Additive.ofMul x) = D := by
  have : NeZero ((N : ℕ) : Ω) := ⟨by
    rw [← map_natCast (algebraMap F Ω)]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hN)⟩
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F Ω (a : F)) N
  have hαint : IsIntegral F α := IsIntegral.of_pow (Nat.pos_of_ne_zero hN) (hα ▸ isIntegral_algebraMap)
  let E : IntermediateField F Ω := IntermediateField.adjoin F {α}
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hαint
  have : NumberField E := NumberField.of_module_finite F E
  have hβ : IntermediateField.AdjoinSimple.gen F α ^ N = algebraMap F E (a : F) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, IntermediateField.AdjoinSimple.coe_gen, hα]
    rfl
  have hdiv : ∀ v ∉ S, (N : ℤ) ∣ WithZero.log (v.valuation F (a : F)) := by
    intro v hv
    have := congrArg (fun D' : sDivisor S => D' ⟨v, hv⟩) ha
    simp only [divS_apply, toMul_ofMul, Finsupp.smul_apply, nsmul_eq_mul] at this
    rw [valuation_eq_exp_neg_ordAt, WithZero.log_exp, this]
    exact ⟨-D ⟨v, hv⟩, by ring⟩
  have hEu : IsUnramifiedOutside S E := fun v hv =>
    Global.Kummer.isUnramifiedIn_of_pow_eq a hβ (adjoin_gen_eq_top F α) v (hNS v hv) (hdiv v hv)
  have hEle : E ≤ maxUnramifiedOutside F Ω S := le_maxUnramifiedOutside S hEu
  have hαS : α ∈ maxUnramifiedOutside F Ω S := hEle (IntermediateField.mem_adjoin_simple_self F α)
  have hα0 : (⟨α, hαS⟩ : maxUnramifiedOutside F Ω S) ≠ 0 := by
    intro h
    have h' : α = 0 := congrArg Subtype.val h
    rw [h', zero_pow hN] at hα
    exact a.ne_zero ((map_eq_zero _).1 hα.symm)
  let x : (maxUnramifiedOutside F Ω S)ˣ := Units.mk0 _ hα0
  have hxN : x ^ N = Units.map (algebraMap F (maxUnramifiedOutside F Ω S) : F →* _) a :=
    Units.ext (Subtype.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, SubmonoidClass.coe_pow]
      exact hα))
  have hx : IsSInvariant S x := by
    intro σ
    apply mem_sUnitsOf_of_mem_rootsOfUnity hN
    rw [mem_rootsOfUnity, mul_pow, ← map_pow, hxN, inv_pow, hxN]
    have : galUnitsHom F _ σ (Units.map (algebraMap F (maxUnramifiedOutside F Ω S) : F →* _) a) =
        Units.map (algebraMap F (maxUnramifiedOutside F Ω S) : F →* _) a :=
      Units.ext (σ.commutes _)
    rw [this, mul_inv_cancel]
  refine ⟨⟨x, hx⟩, ?_⟩
  ext v
  rw [divAbove_apply]
  obtain ⟨w, hw⟩ := exists_underPlace_eq (L := E) v.1
  have hαE : ((x : maxUnramifiedOutside F Ω S) : Ω) ∈ E := IntermediateField.mem_adjoin_simple_self F α
  have h1 := valuation_eq_exp_ordAbove S hx hEle hαE w (hw ▸ v.2)
  have : w.asIdeal.LiesOver v.1.asIdeal := liesOver_iff_eq_underPlace.2 hw.symm
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := hEu v.1 v.2 w.asIdeal inferInstance this
  have h2 := valuation_algebraMap_of_isUnramifiedAt v.1 w (a : F)
  rw [← hβ, map_pow, valuation_eq_exp_neg_ordAt] at h2
  have hgen : IntermediateField.AdjoinSimple.gen F α = ⟨_, hαE⟩ := rfl
  rw [hgen, h1, hw, ← WithZero.exp_nsmul] at h2
  have h3 := congrArg WithZero.log h2
  simp only [WithZero.log_exp, smul_neg, nsmul_eq_mul] at h3
  have h4 := congrArg (fun D' : sDivisor S => D' v) ha
  simp only [divS_apply, toMul_ofMul, Finsupp.smul_apply, nsmul_eq_mul] at h4
  rw [h4] at h3
  have hN' : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have := mul_left_cancel₀ hN' (neg_injective h3)
  exact this
end GroundTheory.ProfCoh
