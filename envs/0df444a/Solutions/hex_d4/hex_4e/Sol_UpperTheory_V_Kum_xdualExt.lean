-- Prove2me | solution 1 for UpperTheory.V.Kum.xdualExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:01.1904+00:00
-- url     : https://prove2.me/submissions/b2f76471-bff3-47a6-9044-3ca5c7a19178

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_e5.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_HomExt
import Definitions.hex_27.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecCompact
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_cb.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_XdualExt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_83.Thm_KStar_TotallyRealRoots_mem_princ
import Theorems.hex_8c.hex_cc.Thm_KStar_TotallyRealRoots_princ_anti
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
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
import Theorems.hex_5c.hex_0a.Thm_UpperTheory_V_Base_cycU_le_levU
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_1e.hex_6a.Thm_UpperTheory_V_Kum_decCompact
import Theorems.hex_00.hex_e9.Thm_UpperTheory_V_Kum_homExt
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
section
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
private theorem UpperTheory.V.Kum.xe_closed {U : Subgroup (G F Ω)} (hU : IsClosed (U : Set (G F Ω))) (n : ℕ) :
    IsClosed (levU l U n : Set (G F Ω)) := by
  have hs : (KStar.TotallyRealRoots.princ l n : Set ℤ_[l]ˣ) =
      Units.val ⁻¹' {x : ℤ_[l] | ‖x - 1‖ ≤ (l : ℝ) ^ (-(n : ℤ))} := by
    ext u
    simp only [SetLike.mem_coe, KStar.TotallyRealRoots.mem_princ, Set.mem_preimage, Set.mem_setOf_eq]
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  have hc : IsClosed (KStar.TotallyRealRoots.princ l n : Set ℤ_[l]ˣ) := by
    rw [hs]
    exact (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).preimage
      Units.continuous_val
  show IsClosed ((U : Set (G F Ω)) ∩ (cycZ F Ω l) ⁻¹' (KStar.TotallyRealRoots.princ l n : Set ℤ_[l]ˣ))
  exact hU.inter (hc.preimage (continuous_cycZ F Ω l))
omit [IsAlgClosure F Ω] in
private theorem UpperTheory.V.Kum.xe_anti (U : Subgroup (G F Ω)) {a b : ℕ} (h : a ≤ b) : levU l U b ≤ levU l U a := inf_le_inf_left _ (Subgroup.comap_mono (KStar.TotallyRealRoots.princ_anti h))
omit [IsAlgClosure F Ω] in
private theorem UpperTheory.V.Kum.xe_inter (U : Subgroup (G F Ω)) (g : G F Ω) (h : ∀ m, g ∈ levU l U m) : g ∈ cycU l U := by
  refine ⟨(h 0).1, ?_⟩
  change g ∈ (cycZ F Ω l).ker
  rw [MonoidHom.mem_ker]
  have hd : ∀ m : ℕ, (l : ℤ_[l]) ^ m ∣ ((cycZ F Ω l g : ℤ_[l]) - 1) := fun m => KStar.TotallyRealRoots.mem_princ.mp (h m).2
  by_contra hne
  have hx : ((cycZ F Ω l g : ℤ_[l]) - 1) ≠ 0 := by
    intro h0
    apply hne
    ext
    rw [sub_eq_zero] at h0
    simpa using h0
  have hv := (PadicInt.mem_span_pow_iff_le_valuation _ hx
    (PadicInt.valuation ((cycZ F Ω l g : ℤ_[l]) - 1) + 1)).mp (Ideal.mem_span_singleton.mpr (hd _))
  omega
private theorem UpperTheory.V.Kum.xe_spread {U : Subgroup (G F Ω)} (hU : IsClosed (U : Set (G F Ω))) (n : ℕ) {M : Type} [Zero M]
    (ψ : levU l U n → M) (hψ : IsLocallyConstant ψ) {C : Set (G F Ω)} (hC : IsCompact C)
    (h : ∀ u : levU l U n, u.1 ∈ C → u.1 ∈ cycU l U → ψ u = 0) :
    ∃ m, n ≤ m ∧ ∀ u : levU l U n, u.1 ∈ C → u.1 ∈ levU l U m → ψ u = 0 := by
  have hZ : IsClosed ({u : levU l U n | ψ u = 0}ᶜ) := (hψ.isOpen_fiber 0).isClosed_compl
  have hB : IsClosed (Subtype.val '' ({u : levU l U n | ψ u = 0}ᶜ) : Set (G F Ω)) :=
    (xe_closed l hU n).isClosedMap_subtype_val _ hZ
  have hBc : IsCompact (C ∩ Subtype.val '' ({u : levU l U n | ψ u = 0}ᶜ)) := hC.inter_right hB
  obtain ⟨i, hi⟩ := hBc.elim_directed_family_closed (fun m => (levU l U (n + m) : Set (G F Ω)))
    (fun m => xe_closed l hU (n + m))
    (by
      ext g
      constructor
      · rintro ⟨⟨hgC, u, hu, rfl⟩, hall⟩
        rw [Set.mem_iInter] at hall
        exfalso
        apply hu
        apply h u hgC
        apply xe_inter l U
        intro m
        exact xe_anti l U (Nat.le_add_left m n) (hall m)
      · intro hg
        exact hg.elim)
    (fun a b => ⟨max a b, xe_anti l U (Nat.add_le_add_left (le_max_left a b) n),
      xe_anti l U (Nat.add_le_add_left (le_max_right a b) n)⟩)
  refine ⟨n + i, Nat.le_add_right n i, ?_⟩
  intro u huC hum
  by_contra hne
  have hmem : u.1 ∈ C ∩ Subtype.val '' ({u : levU l U n | ψ u = 0}ᶜ) ∩ (levU l U (n + i) : Set (G F Ω)) :=
    ⟨⟨huC, u, hne, rfl⟩, hum⟩
  rw [hi] at hmem
  exact hmem
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (N : ℕ) (U : Subgroup (G F Ω)) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M], N ≠ 0 → IsClosed (U : Set (G F Ω)) → ∀ φ ∈ XDual N (cycU l U) R M, ∃ n, ∃ ψ ∈ XDual N (levU l U n) R M, restr R M (cycU_le_levU l U n) ψ = φ := by
  intro F Ω _ _ _ _ _ l _ N U R M _ _ _ hN hU φ hφ
  obtain ⟨hφc, hφa, hφI, hφD⟩ := hφ
  obtain ⟨n, ψ, hψc, hψa, hψφ⟩ := homExt F Ω l U M φ hU hφc hφa
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hext : ∀ (g : G F Ω) (hg : g ∈ cycU l U) (hg' : g ∈ levU l U n), ψ ⟨g, hg'⟩ = φ ⟨g, hg⟩ :=
    fun g hg _ => hψφ ⟨g, hg⟩
  have hC : IsCompact ({g | ∃ A : ValuationSubring Ω, A.valuation (N : Ω) < 1 ∧ g ∈ Dec A} ∪
      {g | ∃ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 ∧ g ∈ Ine (F := F) A}) :=
    (decCompact F Ω N hN).1.union (decCompact F Ω l hl0).2
  obtain ⟨m, hnm, hm⟩ := xe_spread l hU n ψ hψc hC (by
    intro u huC hucyc
    rw [hext u.1 hucyc u.2]
    rcases huC with ⟨A, hA, hD⟩ | ⟨A, hA, hI⟩
    · exact hφD A hA _ hD
    · exact hφI A _ hI)
  refine ⟨m, restr R M (xe_anti l U hnm) ψ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hψc.comp_continuous (continuous_subtype_val.subtype_mk _)
  · intro a b
    simp only [restr, LinearMap.funLeft_apply, map_mul]
    exact hψa _ _
  · intro A u hu
    simp only [restr, LinearMap.funLeft_apply]
    by_cases hA : A.valuation (l : Ω) < 1
    · exact hm _ (Or.inr ⟨A, hA, hu⟩) u.2
    · have hker := (places F Ω l A).2.2.2 hA hu
      have hcu : (u : G F Ω) ∈ cycU l U := ⟨(inf_le_left : levU l U m ≤ U) u.2, hker⟩
      rw [show Subgroup.inclusion (xe_anti l U hnm) u = ⟨u.1, (xe_anti l U hnm) u.2⟩ from rfl, hext _ hcu]
      exact hφI A _ hu
  · intro A hA u hu
    simp only [restr, LinearMap.funLeft_apply]
    exact hm _ (Or.inl ⟨A, hA, hu⟩) u.2
  · funext u
    simp only [restr, LinearMap.funLeft_apply]
    exact hψφ u
end UpperTheory.V.Kum
