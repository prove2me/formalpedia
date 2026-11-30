-- Prove2me | solution 1 for GlobalTheory.EllipticCM.exists_transports
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:40:09.193585+00:00
-- url     : https://prove2.me/submissions/9482e17f-74b5-4880-98b1-5016faa24ba4

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_9c.hex_75.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_exists_mul
import Theorems.hex_23.hex_62.Thm_GlobalTheory_EllipticCM_exists_isAnalyticIso
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_a6.hex_37.Thm_GlobalTheory_EllipticCM_mapPoint_variableChangePoint
import Theorems.hex_c5.hex_e7.Thm_GlobalTheory_EllipticCM_mem_idealSub
import Theorems.hex_f3.hex_b7.Thm_GlobalTheory_EllipticCM_algebraMap_mem_idealSub
import Theorems.hex_ae.hex_90.Thm_GlobalTheory_EllipticCM_torsionIncl_mk
import Theorems.hex_21.hex_7d.Thm_GlobalTheory_EllipticCM_exists_natCast_mul_mem
import Theorems.hex_ed.hex_37.Thm_GlobalTheory_EllipticCM_exists_eq_of_natCast_mul_mem
import Theorems.hex_f7.hex_87.Thm_GlobalTheory_EllipticCM_transports_of_exists
import Theorems.hex_37.hex_8c.Thm_GlobalTheory_EllipticCM_exists_ne_intCast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_80.Thm_GlobalTheory_CMRam_exists_conj_lattice
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_ConjCurve_exists_ideal
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_31.hex_21.Thm_GlobalTheory_ConjPoint_IsConj_nsmul_mem_iff
import Theorems.hex_d6.hex_e9.Thm_GlobalTheory_ConjPoint_exists_conjEquiv
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_52.hex_62.Thm_GlobalTheory_Idele_existsUnique_mulEquiv
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_exists_ideal
import Theorems.hex_e3.hex_cc.Thm_GlobalTheory_Published_IdealInvariantsOneOrbitSt_exists_ideal
import Theorems.hex_80.hex_cc.Thm_GlobalTheory_exists_variableChange_eq_latticeCurve
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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


attribute [local simp] GlobalTheory.EllipticCM.torsionIncl_mk

set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.EllipticCM
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (σ : ℂ ≃ₐ[K] ℂ)
    {X : WeierstrassCurve ℂ} [X.IsElliptic] {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h𝔞 : 𝔞 ≠ 0)
    {ξ : (ℂ ⧸ idealSub 𝔞) ≃+ X.toAffine.Point} (hξ : IsAnalyticIso ξ) :
    ∃ t : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ, Transports σ t h𝔞 ξ := by
  obtain ⟨L, C, h⟩ := exists_variableChange_eq_latticeCurve X
  obtain ⟨α, hα0, hα, hξα⟩ := hξ.exists_mul h
  obtain ⟨L', g2, g3⟩ := CMRam.exists_conj_lattice σ.toRingEquiv L
  obtain ⟨s, hs, hc⟩ := exists_conjEquiv g2 g3
  let f : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
  have hst : ∀ r : 𝓞 K, ∀ l ∈ L.lattice, f r * l ∈ L.lattice := fun r l hl => by
    obtain ⟨x, hx, e⟩ := mem_idealSub.1 ((hα (l / α)).2 (by rwa [mul_div_cancel₀ _ hα0]))
    have := (hα _).1 (algebraMap_mem_idealSub.2 ((𝔞 : Submodule (𝓞 K) K).smul_mem r hx))
    rw [Algebra.smul_def, map_mul, e] at this
    convert this using 1
    simp only [f, RingHom.comp_apply]
    field_simp
  have hmul : ∀ (r : 𝓞 K) {u u' : ℂ}, IsConj L L' σ.toRingEquiv u u' →
      IsConj L L' σ.toRingEquiv (f r * u) (f r * u') := fun r u u' huu => by
    have := huu.mul g2 g3 (hst r)
    rwa [show σ.toRingEquiv (f r) = f r from σ.commutes _] at this
  have hmem : ∀ {u u' : ℂ}, IsConj L L' σ.toRingEquiv u u' → (u ∈ L.lattice ↔ u' ∈ L'.lattice) :=
    fun huu => by simpa using huu.nsmul_mem_iff g2 g3 1
  obtain ⟨r₀, hr₀⟩ := exists_ne_intCast h2
  obtain ⟨I, δ, hI, hδ, hIδ⟩ := ConjCurve.exists_ideal f L'.lattice.toAddSubgroup L'.ω₁ L'.ω₂
    (by simpa using L'.indep.ne_zero 0) (fun z => PeriodPair.mem_lattice)
    (fun r z hz => (hmem (hmul r (.inl ⟨zero_mem _, hz⟩))).1 (by simp)) r₀
    (fun a e => hr₀ a (IsFractionRing.injective (𝓞 K) K ((algebraMap K ℂ).injective
      (e.trans (map_intCast f a).symm))))
  let 𝔟 : FractionalIdeal (𝓞 K)⁰ K := I
  have h𝔟 : 𝔟 ≠ 0 := by simpa [𝔟] using hI
  have hδ' : ∀ z, z ∈ idealSub 𝔟 ↔ δ * z ∈ L'.lattice := fun z => by
    rw [← Submodule.mem_toAddSubgroup, hIδ, mem_idealSub]
    constructor
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hx
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, e⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).2 ⟨c, hc, rfl⟩, (mul_left_cancel₀ hδ e).symm⟩
  let R : K → K → Prop := fun x y =>
    IsConj L L' σ.toRingEquiv (α * algebraMap K ℂ x) (δ * algebraMap K ℂ y)
  have Rtot : ∀ x, ∃ y, R x y := fun x => by
    obtain ⟨w, hw⟩ := latticePoint_surjective L' (s (latticePoint L (α * algebraMap K ℂ x)))
    have hw' := (hc _ _).2 hw.symm
    obtain ⟨n, hn, hx⟩ := exists_natCast_mul_mem h𝔞 x
    have h1 := (hα _).1 (algebraMap_mem_idealSub.2 hx)
    rw [map_mul, map_natCast, mul_left_comm, hw'.nsmul_mem_iff g2 g3] at h1
    obtain ⟨y, hy⟩ := exists_eq_of_natCast_mul_mem (𝔞 := 𝔟) hn (z := w / δ)
      ((hδ' _).2 (by convert h1 using 1; field_simp))
    exact ⟨y, by simp only [R]; rwa [hy, mul_div_cancel₀ _ hδ]⟩
  have Rsurj : ∀ y, ∃ x, R x y := fun y => by
    obtain ⟨w, hw⟩ := latticePoint_surjective L (s.symm (latticePoint L' (δ * algebraMap K ℂ y)))
    have hw' := (hc w _).2 (by rw [hw, s.apply_symm_apply])
    obtain ⟨n, hn, hy⟩ := exists_natCast_mul_mem h𝔟 y
    have h1 := (hδ' _).1 (algebraMap_mem_idealSub.2 hy)
    rw [map_mul, map_natCast, mul_left_comm, ← hw'.nsmul_mem_iff g2 g3] at h1
    obtain ⟨x, hx⟩ := exists_eq_of_natCast_mul_mem (𝔞 := 𝔞) hn (z := w / α)
      ((hα _).2 (by convert h1 using 1; field_simp))
    exact ⟨x, by simp only [R]; rwa [hx, mul_div_cancel₀ _ hα0]⟩
  have Radd : ∀ {x y x' y'}, R x y → R x' y' → R (x + x') (y + y') := fun a b => by
    simpa only [R, map_add, mul_add] using a.add g2 g3 b
  have Rsmul : ∀ (r : 𝓞 K) {x y}, R x y → R (r • x) (r • y) := fun r x y a => by
    have := hmul r a
    rw [mul_left_comm, mul_left_comm (f r)] at this
    simp only [R, Algebra.smul_def, map_mul]
    exact this
  have Rmem : ∀ {x y}, R x y → (x ∈ 𝔞 ↔ y ∈ 𝔟) := fun a => by
    rw [← algebraMap_mem_idealSub, ← algebraMap_mem_idealSub, hα, hδ', hmem a]
  have Runiq : ∀ {x y y'}, R x y → R x y' → (Submodule.Quotient.mk y :
      K ⧸ (𝔟 : Submodule (𝓞 K) K)) = Submodule.Quotient.mk y' := fun a b => by
    have := Rmem (Radd a (Rsmul (-1) b))
    rw [neg_one_smul, neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at this
    exact (Submodule.Quotient.eq _).2 (this.1 (FractionalIdeal.zero_mem _))
  choose F hF using Rtot
  let Φ : K →ₗ[𝓞 K] K ⧸ (𝔟 : Submodule (𝓞 K) K) :=
    { toFun := fun x => Submodule.Quotient.mk (F x)
      map_add' := fun x y => Runiq (hF _) (Radd (hF x) (hF y))
      map_smul' := fun r x => Runiq (hF _) (Rsmul r (hF x)) }
  have hker : (𝔞 : Submodule (𝓞 K) K) = LinearMap.ker Φ := by
    ext x
    exact (Rmem (hF x)).trans (Submodule.Quotient.mk_eq_zero _).symm
  have hΦ : Function.Surjective Φ := fun q => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, hx⟩ := Rsurj y
    exact ⟨x, Runiq (hF x) hx⟩
  obtain ⟨u, ⟨hu, hφ⟩, -⟩ := existsUnique_mulEquiv h𝔞
    ((Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hΦ))
  have h' : C.map (σ : ℂ →+* ℂ) • X.map (σ : ℂ →+* ℂ) = latticeCurve L' := by
    rw [map_variableChange, h]
    simp [latticeCurve, WeierstrassCurve.map, g2, g3, map_ofNat]
  obtain ⟨ξ', hξ', e'⟩ := exists_isAnalyticIso h' hδ hδ'
  obtain ⟨t, rfl⟩ : ∃ t, u = t⁻¹ := ⟨u⁻¹, (inv_inv u).symm⟩
  refine ⟨t, transports_of_exists h𝔞 hu hξ' fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← hφ]
  change _ = ξ' (torsionIncl 𝔟 (Submodule.Quotient.mk (F x)))
  rw [torsionIncl_mk, torsionIncl_mk, hξα, e', mapPoint_variableChangePoint _ h h' hs,
    (hc _ _).1 (hF x)]
end GlobalTheory.EllipticCM
