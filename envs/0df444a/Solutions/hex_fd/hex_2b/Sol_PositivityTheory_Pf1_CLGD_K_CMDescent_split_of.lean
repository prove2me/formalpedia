-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.split_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:42.878172+00:00
-- url     : https://prove2.me/submissions/ebde2bd0-eb7d-42fd-ad0d-4f465926deac

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_c4.hex_41.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_exists_conj
import Theorems.hex_f9.hex_02.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_real_on
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
import Theorems.hex_63.hex_9c.Thm_ReciprocityTheory_Gal_smul_valuation_lt_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
open ComplexConjugate
variable {F E Ω : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [Field Ω]
  [Algebra F E] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [IsAlgClosure E Ω] [IsAlgClosure F Ω] [CharZero Ω]
namespace PositivityTheory.Pf1.CLGD.K.CMDescent
theorem _root_.solution (hFE : ∀ f : F, algebraMap F E f ∈ maximalRealSubfield E)
    (ψ : G F Ω →* ℂˣ) (hψo : IsOpen (ψ.ker : Set (G F Ω)))
    (hψc : ∀ (c : G F Ω) (j : Ω →+* ℂ), (∀ x, j (c x) = conj (j x)) → ψ c = 1)
    (A : ValuationSubring Ω)
    (hψA : ∀ σ ∈ Dec (F := F) A, ψ σ = 1 → ∀ e : E, σ (algebraMap E Ω e) = algebraMap E Ω e)
    (X : CMExt E Ω) (hX : (resG E (E' := X.M) (Ω := Ω)).range = ψ.ker.comap (res F (E := E) (Ω := Ω)))
    (w' : HeightOneSpectrum (𝓞 X.M)) (hw' : IsPlaceOver A w') : IsSplitAt w' := by
  classical
  by_contra hns
  let M := X.M
  let P := maximalRealSubfield M
  let c := IsCMField.complexConj M
  let cO := IsCMField.ringOfIntegersComplexConj M
  have hcc : ∀ m : M, c (c m) = m := IsCMField.complexConj_apply_apply M
  have hcO : ∀ x : 𝓞 M, ((cO x : 𝓞 M) : M) = c x := IsCMField.coe_ringOfIntegersComplexConj M
  have hcOO : ∀ x : 𝓞 M, cO (cO x) = x := fun x => RingOfIntegers.ext (by rw [hcO, hcO, hcc])

  let u : HeightOneSpectrum (𝓞 M) :=
    { asIdeal := w'.asIdeal.comap cO
      isPrime := Ideal.IsPrime.comap cO
      ne_bot := by
        intro h
        apply w'.ne_bot
        rw [eq_bot_iff]
        intro x hx
        have hx' : cO x ∈ w'.asIdeal.comap cO := by rw [Ideal.mem_comap, hcOO]; exact hx
        rw [h, Ideal.mem_bot] at hx'
        rw [Ideal.mem_bot, ← hcOO x, hx', map_zero] }
  have hu : u = w' := by
    by_contra hne
    refine hns ⟨u, hne, ?_⟩
    ext x
    show cO (algebraMap (𝓞 P) (𝓞 M) x) ∈ w'.asIdeal ↔ algebraMap (𝓞 P) (𝓞 M) x ∈ w'.asIdeal
    rw [cO.commutes]
  have hmem : ∀ x : 𝓞 M, cO x ∈ w'.asIdeal ↔ x ∈ w'.asIdeal := fun x =>
    Eq.to_iff (congrArg (fun v : HeightOneSpectrum (𝓞 M) => x ∈ v.asIdeal) hu)

  haveI : IsScalarTower P M Ω := inferInstance
  haveI : IsAlgClosure P Ω := IsAlgClosure.ofAlgebraic P M Ω
  haveI : Normal P Ω := IsAlgClosure.normal P Ω
  let τ : Ω ≃ₐ[P] Ω := c.liftNormal Ω
  have hτ : ∀ m : M, τ (algebraMap M Ω m) = algebraMap M Ω (c m) := fun m => AlgEquiv.liftNormal_commutes c Ω m
  have hA' : IsPlaceOver (τ • A) w' := by
    intro x
    rw [ReciprocityTheory.Gal.smul_valuation_lt_one_iff]
    have : (τ⁻¹ : Ω ≃ₐ[P] Ω) (algebraMap M Ω x) = algebraMap M Ω ((cO x : 𝓞 M) : M) := by
      rw [hcO, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hτ, hcc]
    rw [this, hw' (cO x), hmem]
  obtain ⟨ρ, hρ⟩ := ReciprocityTheory.Gal.exists_smul_eq_of_isPlaceOver (F := M) hw' hA'
  let ρP : Ω ≃ₐ[P] Ω := ρ.restrictScalars P
  let σ : Ω ≃ₐ[P] Ω := ρP⁻¹ * τ
  have hσA : σ • A = A := by
    have h1 : ρP • A = ρ • A := by
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    rw [mul_smul, ← hρ, ← h1, inv_smul_smul]
  have hσM : ∀ m : M, σ (algebraMap M Ω m) = algebraMap M Ω (c m) := by
    intro m
    show ρP⁻¹ (τ (algebraMap M Ω m)) = _
    rw [hτ, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact (ρ.commutes (c m)).symm

  have hPF : ∀ f : F, ∃ p : P, algebraMap F Ω f = algebraMap P Ω p := by
    intro f
    refine ⟨⟨algebraMap E M (algebraMap F E f), ?_⟩, ?_⟩
    · rw [mem_maximalRealSubfield_iff]
      intro φ
      have h := hFE f
      rw [mem_maximalRealSubfield_iff] at h
      exact h (φ.comp (algebraMap E M))
    · show algebraMap F Ω f = algebraMap M Ω (algebraMap E M (algebraMap F E f))
      rw [← IsScalarTower.algebraMap_apply E M Ω, ← IsScalarTower.algebraMap_apply F E Ω]
  let σF : G F Ω :=
    { σ.toRingEquiv with
      commutes' := fun f => by
        obtain ⟨p, hp⟩ := hPF f
        show σ (algebraMap F Ω f) = algebraMap F Ω f
        rw [hp]; exact σ.commutes p }
  have hσFD : σF ∈ Dec (F := F) A := by
    have h1 : σF • A = σ • A := by
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    exact ReciprocityTheory.Gal.mem_Dec.2 (h1.trans hσA)

  have hfix : ∀ x ∈ IntermediateField.fixedField ψ.ker, σF x = x := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hM' : ∀ ρ' : G M Ω, ρ' x = x := by
      intro ρ'
      have h1 : resG E ρ' ∈ (resG E (E' := M) (Ω := Ω)).range := ⟨ρ', rfl⟩
      rw [hX, Subgroup.mem_comap] at h1
      exact hx _ h1
    obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) x).2 hM'
    have hy : y ∈ P := by
      rw [mem_maximalRealSubfield_iff]
      intro φ
      letI : Algebra M ℂ := φ.toAlgebra
      haveI : Algebra.IsAlgebraic M Ω := IsAlgClosure.isAlgebraic
      let j : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[M] ℂ).toRingHom
      have hj : j (algebraMap M Ω y) = φ y := (IsAlgClosed.lift : Ω →ₐ[M] ℂ).commutes y
      obtain ⟨c', hc'⟩ := exists_conj (F := F) j (real_on j)
      have h1 : c' ∈ ψ.ker := hψc c' j hc'
      have h2 := hc' (algebraMap M Ω y)
      rw [hx c' h1, hj] at h2
      exact h2.symm
    show σ (algebraMap M Ω y) = algebraMap M Ω y
    exact σ.commutes (⟨y, hy⟩ : P)
  have hker : σF ∈ ψ.ker := by
    have hcl : IsClosed (ψ.ker : Set (G F Ω)) := Subgroup.isClosed_of_isOpen _ hψo
    have hfs := InfiniteGalois.fixingSubgroup_fixedField (⟨ψ.ker, hcl⟩ : ClosedSubgroup (G F Ω))
    exact hfs.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 hfix)
  have hE := hψA σF hσFD hker
  let σE : G E Ω := liftE F σF hE
  have hσE : σE ∈ (resG E (E' := M) (Ω := Ω)).range := by
    rw [hX, Subgroup.mem_comap, res_liftE]; exact hker
  obtain ⟨ρ', hρ'⟩ := hσE
  apply IsCMField.complexConj_ne_one M
  ext m
  have h1 := hσM m
  have h2 : σ (algebraMap M Ω m) = algebraMap M Ω m := by
    have e := congrArg (fun g : G E Ω => g (algebraMap M Ω m)) hρ'
    exact e.symm.trans (ρ'.commutes m)
  rw [AlgEquiv.one_apply]
  exact (algebraMap M Ω).injective (h1.symm.trans h2)
end PositivityTheory.Pf1.CLGD.K.CMDescent
