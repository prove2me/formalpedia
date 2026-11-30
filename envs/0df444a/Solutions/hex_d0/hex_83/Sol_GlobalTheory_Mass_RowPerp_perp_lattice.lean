-- Prove2me | solution 1 for GlobalTheory.Mass.RowPerp.perp_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:36.139237+00:00
-- url     : https://prove2.me/submissions/6c08963d-ff2d-4ba7-9fbd-b39ce6a56587

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Theorems.hex_e7.hex_35.Thm_GlobalTheory_Mass_RowPerp_exists_smul_mem
import Theorems.hex_4e.hex_ca.Thm_GlobalTheory_Mass_RowPerp_swap_mem
import Theorems.hex_b4.hex_01.Thm_GlobalTheory_Mass_RowPerp_swap_zero
import Theorems.hex_cc.hex_18.Thm_GlobalTheory_Mass_RowPerp_exists_sub_mem
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowPerp
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W]
namespace GlobalTheory.Mass.RowPerp
theorem _root_.solution {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hn : h.Nondegenerate)
    {h0 : W →ₗ⋆[K] W →ₗ[K] K} (hn0 : h0.Nondegenerate) (ι : W →ₗ[K] V) (hι : ∀ x y, h (ι x) (ι y) = h0 x y)
    (X : Submodule K V) (z : V) (T : 𝓞 K) (hT : T ≠ 0) (hz : h z z = -(T : K))
    (hXX : ∀ x ∈ X, ∀ y ∈ X, h x y = 0) (hXz : ∀ x ∈ X, h x z = 0) (hXι : ∀ x ∈ X, ∀ w, h x (ι w) = 0)
    (hzι : ∀ w, h z (ι w) = 0) (hsp : ∀ v, (∀ x ∈ X, h x v = 0) → h z v = 0 → ∃ w, v - ι w ∈ X)
    {Λ : Submodule (𝓞 K) V} (hΛ : Submodule.IsLattice K Λ) (hu : IsUnimodular h Λ) (hzΛ : z ∈ Λ)
    (hprim : ∀ c : K, (∃ l ∈ Λ, c • z - l ∈ X) → ∃ o : 𝓞 K, (o : K) = c)
    (L : Submodule (𝓞 K) W) (hL : ∀ w, w ∈ L ↔ ∃ l ∈ Λ, ι w - l ∈ X) :
    IsIntLat h0 L ∧ Nonempty ((↥(dual h0 L) ⧸ L.comap (dual h0 L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {T})) := by
  have inj := IsFractionRing.injective (𝓞 K) K
  have hT' : (T : K) ≠ 0 := (map_ne_zero_iff _ inj).mpr hT
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, h x y ∈ (1 : Submodule (𝓞 K) K) := fun x hx y hy => by
    rw [← hu, dualBasic_mem_dual] at hy
    exact hy x hx
  let U : Submodule K V := X ⊔ K ∙ z
  have hU : ∀ v, (∀ u ∈ U, h u v = 0) ↔ (∀ x ∈ X, h x v = 0) ∧ h z v = 0 := fun v => by
    refine ⟨fun H => ⟨fun x hx => H x (Submodule.mem_sup_left hx),
      H z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))⟩, fun H u hu => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp [LinearMap.map_smulₛₗ, H.1 x hx, H.2]
  obtain ⟨g, hg⟩ := (U.mkQ ∘ₗ ι).exists_leftInverse_of_injective (by
    rw [eq_bot_iff]
    intro w hw
    have : ι w ∈ U := (Submodule.Quotient.mk_eq_zero U).1 hw
    exact hn0.1 w fun y => by rw [← hι]; exact (hU _).2 ⟨fun x hx => hXι x hx y, hzι y⟩ _ this)
  let π : V →ₗ[K] W := g ∘ₗ U.mkQ
  have hπι : ∀ w, π (ι w) = w := fun w => LinearMap.congr_fun hg w
  have hπU : ∀ u ∈ U, π u = 0 := fun u hu => by
    have : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).2 hu
    simp only [π, LinearMap.comp_apply, this, map_zero]
  have hπX : ∀ x ∈ X, π x = 0 := fun x hx => hπU x (Submodule.mem_sup_left hx)
  have hπz : π z = 0 := hπU z (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
  have hF : ∀ v, (∀ x ∈ X, h x v = 0) → v + (h z v / T) • z - ι (π v) ∈ X := fun v hv => by
    obtain ⟨w, hw⟩ := hsp (v + (h z v / T) • z) (fun x hx => by simp [hv x hx, hXz x hx])
      (by rw [map_add, map_smul, hz, smul_eq_mul]; field_simp; ring)
    have := hπX _ hw
    rw [map_sub, map_add, map_smul, hπz, smul_zero, add_zero, hπι, sub_eq_zero] at this
    rwa [this]
  have hperp : ∀ {w l}, ι w - l ∈ U → ∀ x ∈ X, h x l = 0 := fun {w l} H x hx => by
    have := swap_zero hs ((hU x).2 ⟨fun y hy => hXX y hy x hx, swap_zero hs (hXz x hx)⟩ _ H)
    rwa [map_sub, hXι x hx, zero_sub, neg_eq_zero] at this

  have hpair : ∀ y ∈ L, ∀ l ∈ Λ, (∀ x ∈ X, h x l = 0) → h0 y (π l) ∈ (1 : Submodule (𝓞 K) K) := by
    intro y hy l hl hlX
    obtain ⟨l', hl', e⟩ := (hL y).1 hy
    have e1 := swap_zero hs (hXι _ (hF l hlX) y)
    have e2 := hlX _ e
    rw [map_sub, map_add, map_smul, swap_zero hs (hzι y), smul_zero, add_zero, hι, sub_eq_zero] at e1
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e2
    rw [← e1, e2]
    exact hint _ hl' _ hl
  have hπl : ∀ {w l}, ι w - l ∈ U → π l = w := fun {w l} H => by
    have := hπU _ H
    rw [map_sub, hπι, sub_eq_zero] at this
    exact this.symm
  refine ⟨⟨⟨?_, ?_⟩, fun x hx y hy => ?_⟩, ?_⟩
  · refine (hΛ.fg.map (π.restrictScalars (𝓞 K))).of_le fun w hw => ?_
    obtain ⟨l, hl, e⟩ := (hL w).1 hw
    exact ⟨l, hl, hπl (Submodule.mem_sup_left e)⟩
  · rw [eq_top_iff]
    intro w _
    obtain ⟨d, hd0, hd⟩ := exists_smul_mem hΛ (ι w)
    have h1 : d • w ∈ L := (hL _).2 ⟨_, hd, by
      rw [← algebraMap_smul K d w, map_smul, algebraMap_smul, sub_self]; exact X.zero_mem⟩
    have h2 := Submodule.smul_mem _ (algebraMap (𝓞 K) K d)⁻¹ (Submodule.subset_span (R := K) h1)
    rwa [← algebraMap_smul K d w, inv_smul_smul₀ ((map_ne_zero_iff _ inj).mpr hd0)] at h2
  · obtain ⟨l, hl, e⟩ := (hL y).1 hy
    rw [← hπl (Submodule.mem_sup_left e)]
    exact hpair x hx l hl (hperp (Submodule.mem_sup_left e))
  let A : Submodule (𝓞 K) V := Λ ⊓ (perp h X).restrictScalars (𝓞 K)
  have hA : ∀ y, y ∈ A ↔ y ∈ Λ ∧ ∀ x ∈ X, h x y = 0 := fun y => by simp [A, perp, Submodule.mem_iInf]
  let f1 : A →ₗ[𝓞 K] dual h0 L := ((π.restrictScalars (𝓞 K)) ∘ₗ A.subtype).codRestrict _ fun l => by
    rw [dualBasic_mem_dual]
    exact fun y hy => hpair y hy l ((hA _).1 l.2).1 ((hA _).1 l.2).2
  have s1 : Function.Surjective f1 := fun w => by
    obtain ⟨l, hl, e⟩ := exists_sub_mem hs hn hΛ hu U (ι w) fun y hy hyU => by
      obtain ⟨a, b⟩ := (hU y).1 hyU
      have e := hF y a
      rw [b, zero_div, zero_smul, add_zero] at e
      have e1 := hXι _ e w
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hι] at e1
      refine swap_mem hs ?_
      rw [e1]
      exact (dualBasic_mem_dual h0 L w).1 w.2 _ ((hL _).2 ⟨y, hy, by simpa using X.neg_mem e⟩)
    exact ⟨⟨l, (hA _).2 ⟨hl, hperp e⟩⟩, Subtype.ext (hπl e)⟩
  let g2 : A →ₗ[𝓞 K] K := ((h z).restrictScalars (𝓞 K)) ∘ₗ A.subtype
  have hg2 : ∀ y, g2 y ∈ LinearMap.range (Algebra.linearMap (𝓞 K) K) := fun y =>
    Submodule.mem_one.1 (hint _ hzΛ _ ((hA _).1 y.2).1)
  let f2 := g2.codRestrictOfInjective (Algebra.linearMap (𝓞 K) K) inj hg2
  have hf2 : ∀ y, algebraMap (𝓞 K) K (f2 y) = h z y := fun y =>
    g2.codRestrictOfInjective_comp_apply _ _ hg2 y
  have s2 : Function.Surjective f2 := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hbot : (LinearMap.range f2 : Ideal (𝓞 K)) ≠ ⊥ := fun e => by
      have : f2 ⟨z, (hA _).2 ⟨hzΛ, hXz⟩⟩ = 0 := (Submodule.eq_bot_iff _).1 e _ ⟨_, rfl⟩
      have h2 := hf2 ⟨z, (hA _).2 ⟨hzΛ, hXz⟩⟩
      rw [this, map_zero, hz] at h2
      exact hT' (neg_eq_zero.1 h2.symm)
    obtain ⟨γ, hγ, hγ1⟩ := FractionalIdeal.exists_notMem_one_of_ne_bot (K := K) hbot hne
    rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hbot)] at hγ
    obtain ⟨o, ho⟩ := hprim (star γ) (exists_sub_mem hs hn hΛ hu X _ fun y hy hyX => by
      have := hγ _ (FractionalIdeal.mem_coeIdeal_of_mem _ ⟨⟨y, (hA _).2 ⟨hy, hyX⟩⟩, rfl⟩)
      rw [hf2, FractionalIdeal.mem_one_iff] at this
      rw [LinearMap.map_smulₛₗ, starRingEnd_apply, star_star, LinearMap.smul_apply, smul_eq_mul]
      exact Submodule.mem_one.2 this)
    obtain ⟨t, ht⟩ := star_algebraMap_ringOfIntegers_mem_range o
    refine hγ1 ((FractionalIdeal.mem_one_iff _).2 ⟨t, ?_⟩)
    rw [ht]
    change star (o : K) = γ
    rw [ho, star_star]
  have hker : LinearMap.ker ((L.comap (dual h0 L).subtype).mkQ ∘ₗ f1) =
      LinearMap.ker ((Ideal.span {T}).mkQ ∘ₗ f2) := by
    ext l
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton']
    change π l ∈ L ↔ _
    obtain ⟨a, b⟩ := (hA _).1 l.2
    have e := hF l b
    rw [hL]
    constructor
    · rintro ⟨l', hl', e'⟩
      obtain ⟨o, ho⟩ := hprim (h z l / T) ⟨l' - l, Λ.sub_mem hl' a, by
        convert X.add_mem e e' using 1; abel⟩
      refine ⟨o, inj ?_⟩
      rw [hf2, map_mul]
      change (o : K) * T = _
      rw [ho, div_mul_cancel₀ _ hT']
    · rintro ⟨o, ho⟩
      have h1 : h z l / T = algebraMap (𝓞 K) K o := by
        rw [← hf2, ← ho, map_mul]
        exact mul_div_cancel_right₀ _ hT'
      rw [h1, algebraMap_smul] at e
      exact ⟨_, Λ.add_mem a (Λ.smul_mem o hzΛ), by simpa using X.neg_mem e⟩
  exact ⟨(LinearMap.quotKerEquivOfSurjective ((L.comap (dual h0 L).subtype).mkQ ∘ₗ f1)
      ((Submodule.mkQ_surjective _).comp s1)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective ((Ideal.span {T}).mkQ ∘ₗ f2) ((Submodule.mkQ_surjective _).comp s2)⟩
end GlobalTheory.Mass.RowPerp
