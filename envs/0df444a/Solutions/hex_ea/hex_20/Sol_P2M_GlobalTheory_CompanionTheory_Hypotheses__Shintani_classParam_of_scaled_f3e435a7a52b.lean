-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classParam_of_scaled_f3e435a7a52b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:54:55.004246+00:00
-- url     : https://prove2.me/submissions/2685cfb8-c5fd-4898-aaa8-a593613dbf0b

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
import Theorems.hex_41.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_ideal_47c9354cf1ed
import Theorems.hex_fb.hex_fa.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_of_ideal_7321e0c1062e
import Theorems.hex_b6.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_unit_d307fbfdb063
import Theorems.hex_c5.hex_e3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_unit_mul_e8edb90811f3
import Theorems.hex_d0.hex_a5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_sum_coef_unique_1caaaca1424f
import Theorems.hex_5d.hex_56.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_frac_unique_3931032c1e01
import Theorems.hex_17.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_frac_db8e9ff543ff
import Theorems.hex_55.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_sum_9c9fe4ae8fa8
import Theorems.hex_ab.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneBox_finite_02acb766882d
import Theorems.hex_4f.hex_7d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coe_add_sum_6960dd576186
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution [IsTotallyReal F] {𝔣 𝔞 𝔟 : Ideal (𝓞 F)} {x₀ : 𝓞 F} (h𝔟 : 𝔟 ≠ ⊥) (hx0 : x₀ ≠ 0) (hx1 : x₀ - 1 ∈ 𝔣)
    (hxp : TotPos F (x₀ : F)) (hab : 𝔞 * 𝔟 = Ideal.span {x₀}) {ι : Type} [Fintype ι] {r : ι → ℕ} {w : ∀ c, Fin (r c) → 𝓞 F}
    (hdom : IsConeDomain 𝔣 r (fun c i => (w c i : F))) (hwb : ∀ c i, w c i ∈ 𝔟) (hwf : ∀ c i, w c i ∈ 𝔣) :
    ∃ (J : Type) (_ : Fintype J) (r' : J → ℕ) (y : J → 𝓞 F) (v' : ∀ j, Fin (r' j) → 𝓞 F), ClassParam 𝔣 𝔞 𝔟 r' y v' := by
  classical
  obtain ⟨hr, hli, hpos, hun⟩ := hdom
  haveI : ∀ c, Fintype (coneBox 𝔣 𝔟 (w c)) := fun c => (coneBox_finite 𝔣 𝔟 (w c)).fintype
  let J : Type := Σ c, coneBox 𝔣 𝔟 (w c)
  let r' : J → ℕ := fun j => r j.1
  let y : J → 𝓞 F := fun j => j.2.1
  let v' : ∀ j : J, Fin (r' j) → 𝓞 F := fun j => w j.1
  let ξ : (Σ j : J, (Fin (r' j) → ℕ)) → 𝓞 F := fun p => y p.1 + ∑ i, (p.2 i : 𝓞 F) * v' p.1 i
  have hcoef : ∀ p : (Σ j : J, (Fin (r' j) → ℕ)), ∃ t : Fin (r p.1.1) → ℚ, (∀ i, 0 < t i ∧ t i ≤ 1) ∧
      ((ξ p : 𝓞 F) : F) = ∑ i, ((t i + p.2 i : ℚ) : F) * (w p.1.1 i : F) := fun p => by
    obtain ⟨t, ht, e⟩ := p.1.2.2.2
    exact ⟨t, ht, coe_add_sum (w p.1.1) e p.2⟩
  have hcone : ∀ p : (Σ j : J, (Fin (r' j) → ℕ)), ((ξ p : 𝓞 F) : F) ∈ openCone (fun i => (w p.1.1 i : F)) := fun p => by
    obtain ⟨t, ht, e⟩ := hcoef p
    exact ⟨fun i => t i + p.2 i, fun i => add_pos_of_pos_of_nonneg (ht i).1 (Nat.cast_nonneg _), e⟩
  have hpoint : ∀ p, RayPoint 𝔣 𝔟 (ξ p) := fun p => by
    have ha := p.1.2.2.1
    refine ⟨𝔟.add_mem ha.1 (𝔟.sum_mem fun i _ => 𝔟.mul_mem_left _ (hwb _ i)), ?_, ?_⟩
    · have : ξ p - 1 = (y p.1 - 1) + ∑ i, (p.2 i : 𝓞 F) * v' p.1 i := by
        change y p.1 + ∑ i, (p.2 i : 𝓞 F) * v' p.1 i - 1 = _
        ring
      rw [this]
      exact 𝔣.add_mem ha.2.1 (𝔣.sum_mem fun i _ => 𝔣.mul_mem_left _ (hwf _ i))
    · obtain ⟨t, ht, e⟩ := hcoef p
      rw [e]
      exact totPos_sum (hr _) (hpos _) fun i => add_pos_of_pos_of_nonneg (ht i).1 (Nat.cast_nonneg _)
  have hI := fun p => (hpoint p).exists_ideal hx0 hx1 hxp hab
  choose f hf hfe using hI
  let f' : (Σ j : J, (Fin (r' j) → ℕ)) → {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} := fun p => ⟨f p, hf p⟩
  have hinj : Function.Injective f' := by
    intro p p' hpp
    have hs : Ideal.span {ξ p} = Ideal.span {ξ p'} := by
      rw [← hfe p, ← hfe p']
      exact congrArg (· * 𝔟) (congrArg Subtype.val hpp)
    obtain ⟨u, hu, hue⟩ := (hpoint p).exists_unit (hpoint p') hs
    obtain ⟨q, -, hq⟩ := hun _ (hpoint p).2.2
    have h1u : (1 : (𝓞 F)ˣ) ∈ congUnits 𝔣 := ⟨by simp, fun σ => by simp⟩
    have e1 := hq (⟨1, h1u⟩, p.1.1) (by simpa using hcone p)
    have e2 := hq (⟨u, hu⟩, p'.1.1) (by
      have := hcone p'
      rw [hue] at this
      exact this)
    have e3 := e1.trans e2.symm
    have hc : p.1.1 = p'.1.1 := congrArg Prod.snd e3
    have hu1 : u = 1 := (congrArg (fun z : congUnits 𝔣 × ι => (z.1 : (𝓞 F)ˣ)) e3).symm
    have hξ : ξ p' = ξ p := by rw [hue, hu1]; simp
    obtain ⟨t, ht, e⟩ := hcoef p
    obtain ⟨t', ht', e'⟩ := hcoef p'
    obtain ⟨⟨c, a, ha⟩, m⟩ := p
    obtain ⟨⟨c', a', ha'⟩, m'⟩ := p'
    obtain rfl : c = c' := hc
    rw [hξ] at e'
    have ht2 := sum_coef_unique (hli c) (e.symm.trans e')
    have hm : m = m' := funext fun i => frac_unique (ht i).1 (ht i).2 (ht' i).1 (ht' i).2 (congrFun ht2 i)
    subst hm
    have ha2 : a' = a := add_right_cancel hξ
    subst ha2
    rfl
  have hsurj : Function.Surjective f' := by
    rintro ⟨I, hI1, hI2⟩
    obtain ⟨ξ₀, hξ₀, hIe⟩ := RayPoint.of_ideal hx0 hx1 hxp hab hI2
    obtain ⟨⟨⟨u, hu⟩, c⟩, hmem, -⟩ := hun _ hξ₀.2.2
    obtain ⟨t, ht, e⟩ := hmem
    have h₁ := hξ₀.unit_mul hu
    have hspan : Ideal.span {(u : 𝓞 F) * ξ₀} = Ideal.span {ξ₀} :=
      Ideal.span_singleton_eq_span_singleton.2 (Associated.symm ⟨u, mul_comm _ _⟩)
    choose m s hs0 hs1 hts using fun i => exists_frac (ht i)
    set S : 𝓞 F := ∑ i, (m i : 𝓞 F) * w c i with hS
    have hSc : (S : F) = ∑ i, ((m i : ℚ) : F) * (w c i : F) := by simp [hS, RingOfIntegers.coe_eq_algebraMap]
    have hSf : S ∈ 𝔣 := 𝔣.sum_mem fun i _ => 𝔣.mul_mem_left _ (hwf c i)
    have hSb : S ∈ 𝔟 := 𝔟.sum_mem fun i _ => 𝔟.mul_mem_left _ (hwb c i)
    have ha_coe : ((((u : 𝓞 F) * ξ₀ - S : 𝓞 F)) : F) = ∑ i, (s i : F) * (w c i : F) := by
      have h3 : ((((u : 𝓞 F) * ξ₀ - S : 𝓞 F)) : F) = ((u : 𝓞 F) : F) * (ξ₀ : F) - (S : F) := by
        simp [RingOfIntegers.coe_eq_algebraMap]
      rw [h3, e, hSc, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hts i]; push_cast; ring
    have ha : RayPoint 𝔣 𝔟 ((u : 𝓞 F) * ξ₀ - S) := by
      refine ⟨𝔟.sub_mem h₁.1 hSb, ?_, ?_⟩
      · have : (u : 𝓞 F) * ξ₀ - S - 1 = ((u : 𝓞 F) * ξ₀ - 1) - S := by ring
        rw [this]
        exact 𝔣.sub_mem h₁.2.1 hSf
      · rw [ha_coe]
        exact totPos_sum (hr c) (hpos c) hs0
    let p : (Σ j : J, (Fin (r' j) → ℕ)) := ⟨⟨c, _, ha, s, fun i => ⟨hs0 i, hs1 i⟩, ha_coe⟩, m⟩
    have hp : ξ p = (u : 𝓞 F) * ξ₀ := sub_add_cancel _ _
    refine ⟨p, Subtype.ext (mul_right_cancel₀ h𝔟 ?_)⟩
    change f p * 𝔟 = I * 𝔟
    rw [hfe, hp, hspan, hIe]
  refine ⟨J, inferInstance, r', y, v', h𝔟, fun j => ⟨j.2.2.1.1, j.2.2.1.2.2⟩, fun j i => ⟨hwb _ _, hpos _ _⟩, fun j => ?_,
    Equiv.ofBijective f' ⟨hinj, hsurj⟩, fun p => hfe p⟩
  simpa using (hli j.1).fintype_card_le_finrank
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
