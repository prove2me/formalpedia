-- Prove2me | solution 1 for GlobalTheory.isIso_of_isFinite_of_unique_lift_of_classical_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:33:32.189665+00:00
-- url     : https://prove2.me/submissions/d4f221bb-e7a8-45c1-a05b-c42b3ec84e84

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Theorems.hex_90.hex_ce.Thm_GlobalTheory_bijective_algebraMap_of_subsingleton_algHom
import Theorems.hex_77.hex_8d.Thm_GlobalTheory_exists_ne_zero_forall_exists_two_lifts
import Theorems.hex_de.hex_fc.Thm_GlobalTheory_exists_mem_genericPoints_specializes
import Theorems.hex_f8.hex_1c.Thm_GlobalTheory_exists_factor_of_isLocalRing_of_mem_affineOpen
import Theorems.hex_9f.hex_22.Thm_GlobalTheory_isIntegrallyClosed_sections_of_stalks
import Theorems.hex_4d.hex_fb.Thm_GlobalTheory_isIso_of_isFinite_of_birational
import Theorems.hex_ff.hex_31.Thm_GlobalTheory_padicAlgCl_integral_points
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π],
      IsNormalScheme X → ∀ (W : Scheme.{0}) [IsReduced W] [Nonempty W] (f : W ⟶ X) [IsFinite f],
        (∀ w ∈ genericPoints W, f w = genericPoint X) → ∀ (x : X) (U : X.Opens),
          IsClosed ({x} : Set X) → (U : Set X).Nonempty →
            (∀ (p : ℕ) [Fact p.Prime] (a a' : Sp (OO p) ⟶ W), a ≫ f = a' ≫ f →
              (a ≫ f) (cPt p) = x → Set.range (gPt p ≫ a ≫ f) ⊆ U → a = a') → IsIso f := by
  intro X _ π _ _ hN W _ hW f _ hgen x U hx hU huniq
  have hN' : ∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y) := fun y => (hN y).2
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  haveI hVne : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hV' : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hxV⟩
  have hgenV : ∀ w ∈ genericPoints W, w ∈ f ⁻¹ᵁ V := fun w hw => by
    change f w ∈ V
    rw [hgen w hw]
    exact hηV
  obtain ⟨w₁, hw₁, -⟩ := exists_mem_genericPoints_specializes hW.some
  haveI : Nonempty (f ⁻¹ᵁ V) := ⟨⟨w₁, hgenV w₁ hw₁⟩⟩
  letI := (f.app V).hom.toAlgebra
  haveI : Module.Finite Γ(X, V) Γ(W, f ⁻¹ᵁ V) := f.finite_app V hV
  haveI := isIntegrallyClosed_sections_of_stalks hN' hV
  have hsq : Spec.map (f.app V) ≫ hV.fromSpec = hV'.fromSpec ≫ f := by
    rw [Scheme.Hom.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec f hV hV' le_rfl

  have hpt : ∀ r : Γ(X, V), r ≠ 0 → ∃ (p : ℕ) (_ : Fact p.Prime)
      (φ : Γ(X, V) ⟶ CommRingCat.of (OO p)), φ.hom r ≠ 0 ∧
        (Spec.map φ ≫ hV.fromSpec) (cPt p) = x ∧
          Set.range (gPt p ≫ Spec.map φ ≫ hV.fromSpec) ⊆ U := by
    intro r hr
    have hb : (X.basicOpen r : Set X).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      exact hr ((basicOpen_eq_bot_iff r).mp (TopologicalSpace.Opens.ext h))
    obtain ⟨p, hp, y, hy, hyU⟩ := padicAlgCl_integral_points.1 X π x hx (U ⊓ X.basicOpen r)
      (nonempty_preirreducible_inter U.isOpen (X.basicOpen r).isOpen hU hb)
    obtain ⟨φ, rfl⟩ := exists_factor_of_isLocalRing_of_mem_affineOpen
      (R := CommRingCat.of (OO p)) y hV (hy.symm ▸ hxV)
    refine ⟨p, hp, φ, fun h0 => ?_, hy, fun z hz => (hyU hz).1⟩
    let t : Sp (PadicAlgCl p) := IsLocalRing.closedPoint (PadicAlgCl p)
    have h₁ := (hyU ⟨t, rfl⟩).2
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, SetLike.mem_coe, ← Scheme.Hom.mem_preimage,
      hV.fromSpec_preimage_basicOpen] at h₁
    apply h₁
    change φ.hom r ∈ ((gPt p) t).asIdeal
    rw [h0]
    exact zero_mem _
  haveI : CharZero Γ(X, V) := by
    obtain ⟨p, _, φ, -⟩ := hpt 1 one_ne_zero
    exact φ.hom.charZero
  have hbij : Function.Bijective (algebraMap Γ(X, V) Γ(W, f ⁻¹ᵁ V)) := by
    refine bijective_algebraMap_of_subsingleton_algHom (fun P hP => ?_) fun σ τ => ?_
    · let P' : Spec Γ(W, f ⁻¹ᵁ V) := ⟨P, hP⟩
      obtain ⟨w, hw, hwP⟩ := exists_mem_genericPoints_specializes (hV'.fromSpec P')
      obtain ⟨Q, rfl⟩ : w ∈ Set.range hV'.fromSpec := hV'.range_fromSpec.ge (hgenV w hw)
      refine ⟨Q.asIdeal, Q.isPrime, (PrimeSpectrum.le_iff_specializes Q P').mpr
        (hV'.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp hwP), ?_⟩
      have h₁ : hV.fromSpec (Spec.map (f.app V) Q) = genericPoint X := by
        rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]
        exact hgen _ hw
      have h₂ : hV.fromSpec (Spec.map (f.app V) Q) ⤳
          hV.fromSpec (⊥ : PrimeSpectrum Γ(X, V)) := h₁ ▸ genericPoint_specializes _
      exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr
        (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp h₂))
    · by_contra hne
      obtain ⟨r, hr, H⟩ := exists_ne_zero_forall_exists_two_lifts σ τ hne
      obtain ⟨p, _, φ, hφ, hc, hg⟩ := hpt r hr
      obtain ⟨ψ, ψ', hψ, hψ', hne'⟩ := H (PadicAlgCl p) (OO p) φ.hom hφ
      have key : ∀ ρ : Γ(W, f ⁻¹ᵁ V) →+* OO p, ρ.comp (algebraMap Γ(X, V) Γ(W, f ⁻¹ᵁ V)) = φ.hom →
          (Spec.map (CommRingCat.ofHom ρ) ≫ hV'.fromSpec) ≫ f = Spec.map φ ≫ hV.fromSpec := by
        intro ρ hρ
        rw [Category.assoc, ← hsq, ← Spec.map_comp_assoc]
        congr 2
        exact CommRingCat.hom_ext hρ
      have h := huniq p (Spec.map (CommRingCat.ofHom ψ) ≫ hV'.fromSpec)
        (Spec.map (CommRingCat.ofHom ψ') ≫ hV'.fromSpec) ((key ψ hψ).trans (key ψ' hψ').symm)
        (key ψ hψ ▸ hc) (key ψ hψ ▸ hg)
      exact hne' congr(($(Spec.map_injective ((cancel_mono hV'.fromSpec).mp h))).hom)
  haveI : IsIso (f ∣_ V) := (isIso_morphismRestrict_iff_isIso_app f hV).mpr
    ((ConcreteCategory.isIso_iff_bijective _).mpr hbij)
  have hsub : ∀ w ∈ genericPoints W, w = w₁ := by
    intro w hw
    have hinj : Function.Injective (f ∣_ V) := (f ∣_ V).isOpenEmbedding.injective
    refine congrArg Subtype.val (hinj (a₁ := ⟨w, hgenV w hw⟩) (a₂ := ⟨w₁, hgenV w₁ hw₁⟩) ?_)
    apply Subtype.ext
    exact (morphismRestrict_base_coe f V _).trans (((hgen w hw).trans (hgen w₁ hw₁).symm).trans
      (morphismRestrict_base_coe f V ⟨w₁, hgenV w₁ hw₁⟩).symm)
  haveI : IrreducibleSpace W := by
    rw [irreducibleSpace_def]
    have h : closure ({w₁} : Set W) = ⊤ := by
      refine Set.eq_univ_of_forall fun w => ?_
      obtain ⟨w₀, hw₀, h₀⟩ := exists_mem_genericPoints_specializes w
      exact specializes_iff_mem_closure.mp (hsub w₀ hw₀ ▸ h₀)
    exact h ▸ isIrreducible_singleton.closure
  haveI : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  exact isIso_of_isFinite_of_birational f hN' V hVne
end GlobalTheory
