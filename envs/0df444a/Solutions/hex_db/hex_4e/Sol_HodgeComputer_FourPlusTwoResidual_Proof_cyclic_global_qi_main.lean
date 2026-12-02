-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_main
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:21:16.534155+00:00
-- url     : https://prove2.me/submissions/eb3dbbdd-fba7-4a02-b787-002d21df304c

import Definitions.hex_21.hex_52.Def_HodgeComputerFPT_Cyclic_W16Helper
import Theorems.hex_ac.hex_18.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_global_qi_bicomplex

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section GlobalQIMainProof

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}
variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

omit [CharZero K] in
private lemma algEquiv_deRhamComplexMap_isQuasiIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    (deRhamComplexMap e.toAlgHom).IsQuasiIso :=
  kChainMap_isQuasiIso_of_bijective (deRhamComplexMap e.toAlgHom) fun n => by
    cases n with
    | negSucc _ =>
      exact ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
        fun z => ⟨PUnit.unit, show (_ : PUnit) = (z : PUnit) from rfl⟩⟩
    | ofNat p =>
      refine ⟨fun x y hxy => ?_, fun y => ⟨deRhamMap e.symm.toAlgHom p y, ?_⟩⟩
      · let x' : deRhamModule K A p := x
        let y' : deRhamModule K A p := y
        have h1 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by ext a; exact e.symm_apply_apply a
        have hx : deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p x') = x' := by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
        have hy : deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p y') = y' := by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
        exact hx.symm.trans ((congrArg (deRhamMap e.symm.toAlgHom p) hxy).trans hy)
      · let y' : deRhamModule K B p := y
        have h1 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B := by ext a; exact e.apply_symm_apply a
        change deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p y') = y'
        rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]

private theorem resOpenTHW16_eigen_isQuasiIso :
    (eigenChainMap
      (ωC := omegaW16ChainMap hS ζ hζ)
      (ωD := omegaW16THChainMap hS ζ hζ)
      (resOpenTHW16ChainMap hS)
      (resOpenTHW16_comm_omega hS ζ hζ)
      ζ).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_bicomplex.{u}.resOpenTHW16_eigen_isQuasiIso hS ζ hζ

omit [CharZero K] in
private lemma openImmersion_H_dR_equiv_natural {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (sU : U.toScheme ⟶ Spec (CommRingCat.of K)) (hsU : U.ι ≫ sX = sU)
    (hU : Nonempty (FinAffineCover U.toScheme))
    (W : FinAffineCover U.toScheme)
    (hleTop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (eTop : Sec sX U ≃ₐ[K] Sec sU ⊤)
    (heTop : ∀ x, eTop x = secPullback hsU hleTop x)
    {φ : X ⟶ X} {φU : U.toScheme ⟶ U.toScheme}
    (hφs : φ ≫ sX = sX) (hφUs : φU ≫ sU = sU) (hφU_ι : φU ≫ U.ι = U.ι ≫ φ)
    (hU_le : U ≤ φ ⁻¹ᵁ U) (n : ℤ)
    (equiv : (deRhamComplex K (Sec sX U)).H n ≃ₗ[K] H_dR sU hU n)
    (hequiv : equiv = (((algEquiv_deRhamComplexMap_isQuasiIso eTop).equiv n).trans
      ((cechDeRhamAug_isQuasiIso sU W).equiv n)).trans
      (H_dR_equiv sU hU W n))
    (φ_alg : Sec sX U →ₐ[K] Sec sX U)
    (hφ_alg : φ_alg = secPullback hφs hU_le)
    (x : (deRhamComplex K (Sec sX U)).H n) :
    equiv ((deRhamComplexMap φ_alg).mapH n x) =
      H_dR_pullback hφUs hU hU n (equiv x) := by
  subst hequiv
  subst hφ_alg
  rw [H_dR_pullback_eq_pullbackChainMap hφUs hU hU (FinAffineCover.ofAffine U.toScheme)
      (FinAffineCover.ofAffine U.toScheme) id (fun _ => le_refl _) n]
  have hU0 : ∀ z : (deRhamComplex K (Sec sX U)).H n,
      ((((algEquiv_deRhamComplexMap_isQuasiIso eTop).equiv n).trans
        ((cechDeRhamAug_isQuasiIso sU W).equiv n)).trans
        (H_dR_equiv sU hU W n)) z = H_dR_equiv sU hU (FinAffineCover.ofAffine U.toScheme) n
        ((cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).mapH n
          ((deRhamComplexMap eTop.toAlgHom).mapH n z)) := by
    intro z
    dsimp only [LinearEquiv.trans_apply]
    let ρ0 : Fin W.m → Fin (FinAffineCover.ofAffine U.toScheme).m :=
      fun _ => ⟨0, show 0 < (FinAffineCover.ofAffine U.toScheme).m from Nat.zero_lt_one⟩
    have hρ0 : ∀ i : Fin W.m, W.open_ i ≤ (FinAffineCover.ofAffine U.toScheme).open_ (ρ0 i) :=
      fun _ => le_top
    have href : (refinementMap sU (FinAffineCover.ofAffine U.toScheme) W ρ0 hρ0).comp
        (cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)) =
        cechDeRhamAug sU W := by
      apply KChainMap.ext; intro m; cases m with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat k =>
        refine LinearMap.ext fun η => ?_
        funext p q h α
        cases q with
        | succ _ => exact map_zero (deRhamSecRes sU _ p)
        | zero =>
          have hp : p = k := by have := h.down; omega
          subst hp
          let η' : deRhamModule K (Sec sU ⊤) p := η
          let c0 : (cechDeRhamBicomplex sU (FinAffineCover.ofAffine U.toScheme)).totObj p :=
            (cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).f (Int.ofNat p) η
          have href_ap := refinementMap_apply sU (FinAffineCover.ofAffine U.toScheme) W ρ0 hρ0 p p 0 h c0 α
          exact href_ap.trans (deRhamSecRes_comp_apply sU _ _ p η')
    have hrefH := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) href)
      ((deRhamComplexMap eTop.toAlgHom).mapH n z)
    rw [KChainMap.mapH_comp, refinementMap_mapH_eq_coverIso] at hrefH
    change H_dR_equiv sU hU W n ((cechDeRhamAug sU W).mapH n ((deRhamComplexMap eTop.toAlgHom).mapH n z)) = _
    rw [← hrefH]
    have hc := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sU hU (FinAffineCover.ofAffine U.toScheme) W n)
      ((cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).mapH n ((deRhamComplexMap eTop.toAlgHom).mapH n z))
    simpa [LinearEquiv.trans_apply] using hc
  rw [hU0, hU0]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  have heTop_alg : eTop.toAlgHom = secPullback hsU hleTop := AlgHom.ext heTop
  have hchain_eq :
      (cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).comp
          ((deRhamComplexMap eTop.toAlgHom).comp (deRhamComplexMap (secPullback hφs hU_le))) =
        (pullbackChainMap hφUs (FinAffineCover.ofAffine U.toScheme) (FinAffineCover.ofAffine U.toScheme) id
          (fun _ => le_refl _)).comp
          ((cechDeRhamAug sU (FinAffineCover.ofAffine U.toScheme)).comp (deRhamComplexMap eTop.toAlgHom)) := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat k =>
      refine LinearMap.ext fun η => ?_
      funext p q h α
      cases q with
      | succ _ => exact (map_zero (deRhamMap (secPullback hφUs _) p)).symm
      | zero =>
        have hp : p = k := by have := h.down; omega
        subst hp
        let η' : deRhamModule K (Sec sX U) p := η
        change deRhamMap (secRes sU _) p (deRhamMap eTop.toAlgHom p (deRhamMap (secPullback hφs hU_le) p η')) =
          deRhamMap (secPullback hφUs _) p (deRhamMap (secRes sU _) p (deRhamMap eTop.toAlgHom p η'))
        simp only [← LinearMap.comp_apply, ← deRhamMap_comp, heTop_alg]
        congr 1
        have hL1 : (secRes sU (le_top : (FinAffineCover.ofAffine U.toScheme).inter α ≤ ⊤)).comp
              ((secPullback hsU hleTop).comp (secPullback hφs hU_le)) =
            secPullback (f := U.ι ≫ φ) (by rw [Category.assoc, hφs, hsU])
              (le_top.trans (hleTop.trans (Scheme.Hom.preimage_mono U.ι hU_le))) := by
          rw [← AlgHom.comp_assoc, secRes_comp_secPullback, secPullback_comp]
        have hR1 : (secPullback hφUs (opensInter_le_preimage (FinAffineCover.ofAffine U.toScheme)
              (FinAffineCover.ofAffine U.toScheme) φU id (fun _ => le_refl _) α)).comp
              ((secRes sU (le_top : (FinAffineCover.ofAffine U.toScheme).inter α ≤ ⊤)).comp
                (secPullback hsU hleTop)) =
            secPullback (f := φU ≫ U.ι) (by rw [Category.assoc, hsU, hφUs])
              ((opensInter_le_preimage (FinAffineCover.ofAffine U.toScheme)
                (FinAffineCover.ofAffine U.toScheme) φU id (fun _ => le_refl _) α).trans
                (Scheme.Hom.preimage_mono φU (le_top.trans hleTop))) := by
          rw [secRes_comp_secPullback, secPullback_comp]
        have hcongr : ∀ {f1 f2 : U.toScheme ⟶ X} (hfg : f1 = f2)
            (hsf : f1 ≫ sX = sU) (hsg : f2 ≫ sX = sU)
            (hle1 : (FinAffineCover.ofAffine U.toScheme).inter α ≤ f1 ⁻¹ᵁ U)
            (hle2 : (FinAffineCover.ofAffine U.toScheme).inter α ≤ f2 ⁻¹ᵁ U),
            secPullback hsf hle1 = secPullback hsg hle2 := by
          intro f1 f2 hfg; subst hfg; intro _ _ _ _; rfl
        exact congrArg (fun ψ => deRhamMap ψ p) (hL1.trans ((hcongr hφU_ι.symm _ _ _ _).trans hR1.symm))
  have hmap := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) hchain_eq) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using hmap

private lemma openTHSecTopEquiv_apply (hH : H.IsHomogeneous 6)
    (y : Sec (sT K H hH) (openTH hH)) :
    openTHSecTopEquiv hH y =
      secPullback (sX := sTH hH) (f := (openTH hH).ι) rfl (by rw [Scheme.Opens.ι_preimage_self]) y :=
  rfl

lemma openTH_H_dR_equiv_omega (n : ℤ)
    (x : (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog))).H n) :
    openTH_H_dR_equiv hS n ((deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)).mapH n x) =
      H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
        (openTHHasFinAffineCover hS.isHomog)
        (openTHHasFinAffineCover hS.isHomog) n (openTH_H_dR_equiv hS n x) :=
  openImmersion_H_dR_equiv_natural (openTH hS.isHomog) (sTH hS.isHomog) rfl
    (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS)
    (by rw [Scheme.Opens.ι_preimage_self])
    (openTHSecTopEquiv hS.isHomog) (openTHSecTopEquiv_apply hS.isHomog)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTH_comp_sTH hS ζ hζ) (omegaTH_comp_ι hS ζ hζ) _ n
    (openTH_H_dR_equiv hS n) rfl (omegaOpenTHAlg hS ζ hζ) rfl x

lemma openTH_H_dR_equiv_sigma (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (x : (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog))).H n) :
    openTH_H_dR_equiv hS n ((deRhamComplexMap (sigmaOpenTHAlg hS hσH)).mapH n x) =
      H_dR_pullback (sigmaTH_comp_sTH hS hσH)
        (openTHHasFinAffineCover hS.isHomog)
        (openTHHasFinAffineCover hS.isHomog) n (openTH_H_dR_equiv hS n x) :=
  openImmersion_H_dR_equiv_natural (openTH hS.isHomog) (sTH hS.isHomog) rfl
    (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS)
    (by rw [Scheme.Opens.ι_preimage_self])
    (openTHSecTopEquiv hS.isHomog) (openTHSecTopEquiv_apply hS.isHomog)
    (sigmaTK_comp_sT K H hS.isHomog hσH) (sigmaTH_comp_sTH hS hσH) (sigmaTH_comp_ι hS hσH) _ n
    (openTH_H_dR_equiv hS n) rfl (sigmaOpenTHAlg hS hσH) rfl x

private lemma openTH_le_omega_preimage :
    openTH hS.isHomog ≤ omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ openTH hS.isHomog := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

omit [CharZero K] in
private lemma secPullback_pow_three_eq_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (hω3 : ω ≫ ω ≫ ω = 𝟙 X)
    (U : X.Opens) (hU : U ≤ ω ⁻¹ᵁ U) :
    (secPullback hωs hU).comp ((secPullback hωs hU).comp (secPullback hωs hU)) = AlgHom.id K (Sec sX U) := by
  have hU2 : U ≤ (ω ≫ ω) ⁻¹ᵁ U := fun _ hx => hU (hU hx)
  have hω2s : (ω ≫ ω) ≫ sX = sX := by rw [Category.assoc, hωs, hωs]
  have h1 := secPullback_comp hωs hωs hU hU
  have h2 := secPullback_comp hωs hω2s hU hU2
  have hcongr : ∀ {f g : X ⟶ X} (hfg : f = g) (hsf : f ≫ sX = sX) (hsg : g ≫ sX = sX)
      (hle_f : U ≤ f ⁻¹ᵁ U) (hle_g : U ≤ g ⁻¹ᵁ U),
      secPullback hsf hle_f = secPullback hsg hle_g := by
    intro f g hfg; subst hfg; intro _ _ _ _; rfl
  rw [h1, h2, hcongr hω3 _ (Category.id_comp _) _ (le_refl _)]
  exact secPullback_id U (le_refl _)

private lemma omegaOpenTHChain_pow_three :
    (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)).comp
      ((deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)).comp (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))) =
      KChainMap.id _ := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap _ p).comp ((deRhamMap _ p).comp (deRhamMap _ p)) = LinearMap.id
    rw [← deRhamMap_comp, ← deRhamMap_comp]
    have h3 : (omegaOpenTHAlg hS ζ hζ).comp ((omegaOpenTHAlg hS ζ hζ).comp (omegaOpenTHAlg hS ζ hζ)) =
        AlgHom.id K _ :=
      secPullback_pow_three_eq_id (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (omegaTK_pow_three K H hS.isHomog ζ hζ) (openTH hS.isHomog)
        (openTH_le_omega_preimage hS ζ hζ)
    rw [h3, deRhamMap_id]

private def kerEquivOfConj {V W : Type u} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (e : V ≃ₗ[K] W) (f : V →ₗ[K] V) (g : W →ₗ[K] W) (μ : K)
    (hconj : ∀ v, e (f v) = g (e v)) :
    LinearMap.ker (f - μ • LinearMap.id) ≃ₗ[K] LinearMap.ker (g - μ • LinearMap.id) :=
  LinearEquiv.ofLinearMap
    { toFun := fun ⟨v, hv⟩ => ⟨e v, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
            ← hconj v]
        have hv' : f v = μ • v := by
          simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] using hv
        rw [hv', map_smul]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    { toFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
        apply e.injective
        have hw' : g w = μ • w := by
          simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] using hw
        rw [hconj, map_smul, e.apply_symm_apply, hw']⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w))
    (LinearMap.ext fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v))

private def kComplex_eigen_equiv
    {V₁ V₂ : Type u} [AddCommGroup V₁] [AddCommGroup V₂] [Module K V₁] [Module K V₂]
    {C₁ C₂ C₃ : KComplex.{u, u} K}
    (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂)
    (ω₁ : KChainMap C₁ C₁) (ω₂ : KChainMap C₂ C₂) (ω₃ : KChainMap C₃ C₃)
    (jC : KChainMap C₁ C₂)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ)
    (e₁ : C₁.H n ≃ₗ[K] V₁) (e₂ : C₂.H n ≃ₗ[K] V₂) (eOpen : C₃.H n ≃ₗ[K] V₂)
    (hf₁ : ∀ v, e₁.symm (f₁ v) = ω₁.mapH n (e₁.symm v))
    (hf₂ : ∀ y, e₂ (ω₂.mapH n y) = f₂ (e₂ y))
    (heOpen_ω : ∀ z, eOpen (ω₃.mapH n z) = f₂ (eOpen z))
    (hω₁ : ω₁.comp (ω₁.comp ω₁) = KChainMap.id C₁)
    (hω₂ : ω₂.comp (ω₂.comp ω₂) = KChainMap.id C₂)
    (hω₃ : ω₃.comp (ω₃.comp ω₃) = KChainMap.id C₃)
    (hcomm : ω₂.comp jC = jC.comp ω₁)
    (hqis : (eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).IsQuasiIso) :
    LinearMap.ker (f₁ - μ • LinearMap.id) ≃ₗ[K] (eigenComplex C₃ ω₃ μ).H n :=
  let eq1 := kerEquivOfConj e₁.symm f₁ (ω₁.mapH n) μ hf₁
  let eq2 := (eigenComplex_H_equiv_ker ω₁ hω₁ μ hμ3 n).symm
  let eq3 := hqis.equiv n
  let eq4 := eigenComplex_H_equiv_ker ω₂ hω₂ μ hμ3 n
  let eq5 := kerEquivOfConj (e₂.trans eOpen.symm) (ω₂.mapH n) (ω₃.mapH n) μ (fun y => by
    apply eOpen.injective
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, heOpen_ω,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hf₂])
  let eq6 := (eigenComplex_H_equiv_ker ω₃ hω₃ μ hμ3 n).symm
  ((((eq1.trans eq2).trans eq3).trans eq4).trans eq5).trans eq6

private lemma kComplex_eigen_equiv_comp
    {V₁ V₂ : Type u} [AddCommGroup V₁] [AddCommGroup V₂] [Module K V₁] [Module K V₂]
    {C₁ C₂ C₃ : KComplex.{u, u} K}
    (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂) (g : V₁ →ₗ[K] V₂)
    (ω₁ : KChainMap C₁ C₁) (ω₂ : KChainMap C₂ C₂) (ω₃ : KChainMap C₃ C₃)
    (jC : KChainMap C₁ C₂)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ)
    (e₁ : C₁.H n ≃ₗ[K] V₁) (e₂ : C₂.H n ≃ₗ[K] V₂) (eOpen : C₃.H n ≃ₗ[K] V₂)
    (hf₁ : ∀ v, e₁.symm (f₁ v) = ω₁.mapH n (e₁.symm v))
    (hf₂ : ∀ y, e₂ (ω₂.mapH n y) = f₂ (e₂ y))
    (heOpen_ω : ∀ z, eOpen (ω₃.mapH n z) = f₂ (eOpen z))
    (hg : ∀ v, g v = e₂ (jC.mapH n (e₁.symm v)))
    (hω₁ : ω₁.comp (ω₁.comp ω₁) = KChainMap.id C₁)
    (hω₂ : ω₂.comp (ω₂.comp ω₂) = KChainMap.id C₂)
    (hω₃ : ω₃.comp (ω₃.comp ω₃) = KChainMap.id C₃)
    (hcomm : ω₂.comp jC = jC.comp ω₁)
    (hqis : (eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).IsQuasiIso)
    (x : LinearMap.ker (f₁ - μ • LinearMap.id)) :
    eOpen ((eigenIncl C₃ ω₃ μ).mapH n
      (kComplex_eigen_equiv f₁ f₂ ω₁ ω₂ ω₃ jC μ hμ3 n e₁ e₂ eOpen hf₁ hf₂ heOpen_ω
        hω₁ hω₂ hω₃ hcomm hqis x)) = g x.1 := by
  rw [hg x.1]
  simp only [kComplex_eigen_equiv, LinearEquiv.trans_apply]
  have h6 : ∀ y : LinearMap.ker (ω₃.mapH n - μ • LinearMap.id),
      (eigenIncl C₃ ω₃ μ).mapH n ((eigenComplex_H_equiv_ker ω₃ hω₃ μ hμ3 n).symm y) = y.1 := fun y =>
    congrArg Subtype.val ((eigenComplex_H_equiv_ker ω₃ hω₃ μ hμ3 n).apply_symm_apply y)
  rw [h6]
  change eOpen (eOpen.symm (e₂ _)) = e₂ (jC.mapH n (e₁.symm x.1))
  rw [LinearEquiv.apply_symm_apply]
  congr 1
  have hincl_comm : ∀ z : (eigenComplex C₁ ω₁ μ).H n,
      (eigenIncl C₂ ω₂ μ).mapH n ((eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).mapH n z) =
        jC.mapH n ((eigenIncl C₁ ω₁ μ).mapH n z) := fun z => by
    have h1 := LinearMap.congr_fun (KChainMap.mapH_comp (eigenIncl C₂ ω₂ μ)
      (eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ) n) z
    have h2 := LinearMap.congr_fun (KChainMap.mapH_comp jC (eigenIncl C₁ ω₁ μ) n) z
    exact h1.symm.trans h2
  change (eigenIncl C₂ ω₂ μ).mapH n ((eigenChainMap (ωC := ω₁) (ωD := ω₂) jC hcomm μ).mapH n
      ((eigenComplex_H_equiv_ker ω₁ hω₁ μ hμ3 n).symm ⟨e₁.symm x.1, _⟩)) = _
  rw [hincl_comm]
  congr 1
  exact congrArg Subtype.val ((eigenComplex_H_equiv_ker ω₁ hω₁ μ hμ3 n).apply_symm_apply _)

omit [CharZero K] in
private lemma H_dR_pullback_conj_symm {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (U : FinAffineCover X)
    (hU : ∀ i : Fin U.m, U.open_ i ≤ ω ⁻¹ᵁ U.open_ i)
    (φ : KChainMap (cechDeRhamComplex sX U) (cechDeRhamComplex sX U))
    (hφ : φ = pullbackChainMap hωs U U id hU) (n : ℤ) (v : H_dR sX hX n) :
    (H_dR_equiv sX hX U n).symm (H_dR_pullback hωs hX hX n v) =
      φ.mapH n ((H_dR_equiv sX hX U n).symm v) := by
  subst hφ
  have hω := H_dR_pullback_eq_pullbackChainMap hωs hX hX U U id hU n
  have h := congrArg (H_dR_equiv sX hX U n).symm (LinearMap.congr_fun hω v)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h

omit [CharZero K] in
private lemma H_dR_pullback_conj_fwd {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω : X ⟶ X} (hωs : ω ≫ sX = sX) (U : FinAffineCover X)
    (hU : ∀ i : Fin U.m, U.open_ i ≤ ω ⁻¹ᵁ U.open_ i)
    (φ : KChainMap (cechDeRhamComplex sX U) (cechDeRhamComplex sX U))
    (hφ : φ = pullbackChainMap hωs U U id hU) (n : ℤ)
    (y : (cechDeRhamComplex sX U).H n) :
    H_dR_equiv sX hX U n (φ.mapH n y) =
      H_dR_pullback hωs hX hX n (H_dR_equiv sX hX U n y) := by
  subst hφ
  have hω := H_dR_pullback_eq_pullbackChainMap hωs hX hX U U id hU n
  have h := (LinearMap.congr_fun hω (H_dR_equiv sX hX U n y)).symm
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h

omit [CharZero K] in
private lemma H_dR_pullback_eq_chain {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    {j : X ⟶ Y} (hjs : j ≫ sY = sX)
    (U : FinAffineCover Y) (V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (φ : KChainMap (cechDeRhamComplex sY U) (cechDeRhamComplex sX V))
    (hφ : φ = pullbackChainMap hjs V U ρ hj) (n : ℤ) (v : H_dR sY hY n) :
    H_dR_pullback hjs hX hY n v =
      H_dR_equiv sX hX V n (φ.mapH n ((H_dR_equiv sY hY U n).symm v)) := by
  subst hφ
  exact LinearMap.congr_fun (H_dR_pullback_eq_pullbackChainMap hjs hX hY V U ρ hj n) v

private lemma omegaTK_pullback_conj_w16 (n : ℤ)
    (v : H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n) :
    (H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n).symm
      (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n v) =
    (omegaW16ChainMap hS ζ hζ).mapH n
      ((H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n).symm v) :=
  H_dR_pullback_conj_symm (tkHasFinAffineCover K H hS.isHomog)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T hS)
    (smoothCover16T_le_omega_preimage hS ζ hζ) (omegaW16ChainMap hS ζ hζ) rfl n v

private lemma omegaTH_pullback_conj_w16 (n : ℤ)
    (y : (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS)).H n) :
    H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n
      ((omegaW16THChainMap hS ζ hζ).mapH n y) =
    H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
      (openTHHasFinAffineCover hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n
      (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n y) :=
  H_dR_pullback_conj_fwd (openTHHasFinAffineCover hS.isHomog)
    (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH hS)
    (smoothCover16TH_le_omega_preimage hS ζ hζ) (omegaW16THChainMap hS ζ hζ) rfl n y

private lemma openTH_pullback_eq_w16 (n : ℤ)
    (v : H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n) :
    H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
      (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n v =
    H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n
      ((resOpenTHW16ChainMap hS).mapH n
        ((H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n).symm v)) :=
  H_dR_pullback_eq_chain (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog)
    (sX := sTH hS.isHomog) (j := (openTH hS.isHomog).ι) rfl
    (smoothCover16T hS) (smoothCover16TH hS) id (fun _ => le_refl _)
    (resOpenTHW16ChainMap hS) rfl n v

omit [CharZero K] in
lemma mem_H_dR_eigen_of_comm {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (hX : Nonempty (FinAffineCover X))
    {ω σ : X ⟶ X} (hωs : ω ≫ sX = sX) (hσs : σ ≫ sX = sX)
    (hcomm_hom : ω ≫ σ = σ ≫ ω) (μ : K) (n : ℤ)
    {v : H_dR sX hX n} (hv : v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id)) :
    H_dR_pullback hσs hX hX n v ∈ LinearMap.ker (H_dR_pullback hωs hX hX n - μ • LinearMap.id) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hv' : H_dR_pullback hωs hX hX n v = μ • v := by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] using hv
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hωs hσs hX hX hX n) v
  have h2 := LinearMap.congr_fun (H_dR_pullback_comp hσs hωs hX hX hX n) v
  have hcongr : ∀ {f g : X ⟶ X} (hfg : f = g) (hsf : f ≫ sX = sX) (hsg : g ≫ sX = sX),
      H_dR_pullback hsf hX hX n v = H_dR_pullback hsg hX hX n v := by
    intro f g hfg; subst hfg; intro _ _; rfl
  have hcomm := h1.symm.trans ((hcongr hcomm_hom _ _).trans h2)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hv', map_smul]

omit [CharZero K] in
lemma H_dR_pullback_comm_sq {X Y Z W : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
    {f1 : X ⟶ Y} {g1 : Y ⟶ W} {f2 : X ⟶ Z} {g2 : Z ⟶ W}
    (hf1 : f1 ≫ sY = sX) (hg1 : g1 ≫ sW = sY) (hf2 : f2 ≫ sZ = sX) (hg2 : g2 ≫ sW = sZ)
    (hsq : f1 ≫ g1 = f2 ≫ g2)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (hW : Nonempty (FinAffineCover W))
    (n : ℤ) (v : H_dR sW hW n) :
    H_dR_pullback hf1 hX hY n (H_dR_pullback hg1 hY hW n v) =
      H_dR_pullback hf2 hX hZ n (H_dR_pullback hg2 hZ hW n v) := by
  have h1 := LinearMap.congr_fun (H_dR_pullback_comp hf1 hg1 hX hY hW n) v
  have h2 := LinearMap.congr_fun (H_dR_pullback_comp hf2 hg2 hX hZ hW n) v
  have hcongr : ∀ {a b : X ⟶ W} (hab : a = b) (hsa : a ≫ sW = sX) (hsb : b ≫ sW = sX),
      H_dR_pullback hsa hX hW n v = H_dR_pullback hsb hX hW n v := by
    intro a b hab; subst hab; intro _ _; rfl
  have h := h1.symm.trans ((hcongr hsq _ _).trans h2)
  simpa only [LinearMap.comp_apply] using h

theorem exists_H_dR_cyclic_zeta_equiv_open (n : ℤ) :
    ∃ e, IsOpenRestrictionEquiv hS ζ hζ n e :=
  ⟨@kComplex_eigen_equiv K _ _
      (H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
      (H_dR (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
      (H_dR.addCommGroup _ _ n) (H_dR.addCommGroup _ _ n)
      (H_dR.module _ _ n) (H_dR.module _ _ n)
      (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
      (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS))
      (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
      (H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
        (openTHHasFinAffineCover hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
      (omegaW16ChainMap hS ζ hζ) (omegaW16THChainMap hS ζ hζ)
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) (resOpenTHW16ChainMap hS)
      ζ (zeta_cube hζ) n
      (H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n)
      (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n)
      (openTH_H_dR_equiv hS n)
      (omegaTK_pullback_conj_w16 hS ζ hζ n) (omegaTH_pullback_conj_w16 hS ζ hζ n)
      (openTH_H_dR_equiv_omega hS ζ hζ n)
      (omegaW16ChainMap_pow_three hS ζ hζ) (omegaW16THChainMap_pow_three hS ζ hζ)
      (omegaOpenTHChain_pow_three hS ζ hζ) (resOpenTHW16_comm_omega hS ζ hζ)
      (resOpenTHW16_eigen_isQuasiIso hS ζ hζ),
    ⟨fun x =>
      @kComplex_eigen_equiv_comp K _ _
        (H_dR (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
        (H_dR (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
        (H_dR.addCommGroup _ _ n) (H_dR.addCommGroup _ _ n)
        (H_dR.module _ _ n) (H_dR.module _ _ n)
        (cechDeRhamComplex (sT K H hS.isHomog) (smoothCover16T hS))
        (cechDeRhamComplex (sTH hS.isHomog) (smoothCover16TH hS))
        (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
          (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
        (H_dR_pullback (omegaTH_comp_sTH hS ζ hζ)
          (openTHHasFinAffineCover hS.isHomog) (openTHHasFinAffineCover hS.isHomog) n)
        (H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
          (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
        (omegaW16ChainMap hS ζ hζ) (omegaW16THChainMap hS ζ hζ)
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) (resOpenTHW16ChainMap hS)
        ζ (zeta_cube hζ) n
        (H_dR_equiv (sT K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) (smoothCover16T hS) n)
        (H_dR_equiv (sTH hS.isHomog) (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS) n)
        (openTH_H_dR_equiv hS n)
        (omegaTK_pullback_conj_w16 hS ζ hζ n) (omegaTH_pullback_conj_w16 hS ζ hζ n)
        (openTH_H_dR_equiv_omega hS ζ hζ n) (openTH_pullback_eq_w16 hS n)
        (omegaW16ChainMap_pow_three hS ζ hζ) (omegaW16THChainMap_pow_three hS ζ hζ)
        (omegaOpenTHChain_pow_three hS ζ hζ) (resOpenTHW16_comm_omega hS ζ hζ)
        (resOpenTHW16_eigen_isQuasiIso hS ζ hζ) x⟩⟩

end GlobalQIMainProof

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.CyclicGlobalQIProp.{u} where
  exists_H_dR_cyclic_zeta_equiv_open := @FptCyclicHomotopy.exists_H_dR_cyclic_zeta_equiv_open.{u}
  openTH_H_dR_equiv_sigma := fun {_K} _ _ {_H} hS hσH n v => (FptCyclicHomotopy.openTH_H_dR_equiv_sigma.{u} hS hσH n v).symm
  mem_H_dR_eigen_of_comm := fun {_K} _ _ => @FptCyclicHomotopy.mem_H_dR_eigen_of_comm.{u} _ _
  H_dR_pullback_comm_sq := fun {_K} _ _ => @FptCyclicHomotopy.H_dR_pullback_comm_sq.{u} _ _
