-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_final
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:04:03.382078+00:00
-- url     : https://prove2.me/submissions/639f2686-b1c3-40e4-9e0c-eccabc4f0e97

import Definitions.hex_dc.hex_53.Def_HodgeComputerFPT_GriffithsSurj_Final
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section GlobalFinalProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

omit [CharZero K] in
private lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

omit [CharZero K] in
private lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

omit [CharZero K] in
private lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

omit [CharZero K] in
private lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

omit [CharZero K] in
private lemma deRhamMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f₁ p (deRhamMap f₂ p x) = deRhamMap g₁ p (deRhamMap g₂ p x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp, ← deRhamMap_comp, h]

omit [CharZero K] in
private lemma deRhamMap_comp_apply_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (g : A →ₐ[K] B) (fg : A →ₐ[K] C) (h : fg = f.comp g)
    (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f p (deRhamMap g p x) = deRhamMap fg p x := by
  rw [h, ← LinearMap.comp_apply, ← deRhamMap_comp]

omit [CharZero K] in
private lemma eigenIncl_mapH_eigenChainMap {C D : KComplex K}
    (ωC : KChainMap C C) (ωD : KChainMap D D)
    (f : KChainMap C D) (hcomm : ωD.comp f = f.comp ωC) (ζ : K) (n : ℤ)
    (x : (eigenComplex C ωC ζ).H n) :
    (eigenIncl D ωD ζ).mapH n ((eigenChainMap f hcomm ζ).mapH n x) =
      f.mapH n ((eigenIncl C ωC ζ).mapH n x) := by
  have heq : (eigenIncl D ωD ζ).comp (eigenChainMap f hcomm ζ) = f.comp (eigenIncl C ωC ζ) :=
    KChainMap.ext fun _ => LinearMap.ext fun _ => rfl
  have h1 := LinearMap.congr_fun (KChainMap.mapH_comp (eigenIncl D ωD ζ) (eigenChainMap f hcomm ζ) n) x
  have h2 := LinearMap.congr_fun (KChainMap.mapH_comp f (eigenIncl C ωC ζ) n) x
  have h3 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) heq) x
  exact h1.symm.trans (h3.trans h2)

omit [CharZero K] in
private lemma mapH_comm_of_chain_comm {C D : KComplex K}
    (f : KChainMap C D) (gC : KChainMap C C) (gD : KChainMap D D)
    (heq : f.comp gC = gD.comp f) (n : ℤ) (x : C.H n) :
    f.mapH n (gC.mapH n x) = gD.mapH n (f.mapH n x) := by
  have h1 := LinearMap.congr_fun (KChainMap.mapH_comp f gC n) x
  have h2 := LinearMap.congr_fun (KChainMap.mapH_comp gD f n) x
  have h3 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) heq) x
  exact h1.symm.trans (h3.trans h2)

omit [CharZero K] in
private lemma deRhamMap_mem_eigenSubmodule {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (ωA : A →ₐ[K] A) (ωB : B →ₐ[K] B)
    (hcomm : f.comp ωA = ωB.comp f) (ζ : K) (p : ℕ)
    (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f p z ∈ eigenSubmodule (deRhamComplex K B) (deRhamComplexMap ωB) ζ (Int.ofNat p) := by
  refine (mem_eigenSubmodule_iff (deRhamComplex K B) (deRhamComplexMap ωB) ζ (Int.ofNat p) _).mpr ?_
  have h1 : deRhamMap ωA p z = ζ • z :=
    (mem_eigenSubmodule_iff (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p) z).mp hz
  change deRhamMap ωB p (deRhamMap f p z) = ζ • deRhamMap f p z
  rw [deRhamMap_square ωB f f ωA hcomm.symm p z, h1, map_smul]

omit [CharZero K] in
private lemma deRhamMap_comp2_mem_eigenSubmodule {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (f1 : B →ₐ[K] C) (f2 : A →ₐ[K] B) (ωA : A →ₐ[K] A) (ωC : C →ₐ[K] C)
    (hcomm : (f1.comp f2).comp ωA = ωC.comp (f1.comp f2)) (ζ : K) (p : ℕ)
    (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f1 p (deRhamMap f2 p z) ∈
      eigenSubmodule (deRhamComplex K C) (deRhamComplexMap ωC) ζ (Int.ofNat p) := by
  rw [deRhamMap_comp_apply_eq f1 f2 (f1.comp f2) rfl p z]
  exact deRhamMap_mem_eigenSubmodule (f1.comp f2) ωA ωC hcomm ζ p z hz

omit [CharZero K] in
private lemma deRhamMap_comp3_mem_eigenSubmodule {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f1 : C →ₐ[K] D) (f2 : B →ₐ[K] C) (f3 : A →ₐ[K] B)
    (ωA : A →ₐ[K] A) (ωD : D →ₐ[K] D)
    (hcomm : (f1.comp (f2.comp f3)).comp ωA = ωD.comp (f1.comp (f2.comp f3)))
    (ζ : K) (p : ℕ) (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f1 p (deRhamMap f2 p (deRhamMap f3 p z)) ∈
      eigenSubmodule (deRhamComplex K D) (deRhamComplexMap ωD) ζ (Int.ofNat p) := by
  rw [deRhamMap_comp_apply_eq f2 f3 (f2.comp f3) rfl p z,
      deRhamMap_comp_apply_eq f1 (f2.comp f3) (f1.comp (f2.comp f3)) rfl p z]
  exact deRhamMap_mem_eigenSubmodule (f1.comp (f2.comp f3)) ωA ωD hcomm ζ p z hz

omit [CharZero K] in
private lemma secPullback_comm_of_hom_comm {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f g : X ⟶ X} (hf : f ≫ sX = sX) (hg : g ≫ sX = sX) (hcomm : f ≫ g = g ≫ f)
    {U : X.Opens} (hfU : U ≤ f ⁻¹ᵁ U) (hgU : U ≤ g ⁻¹ᵁ U) :
    (secPullback hf hfU).comp (secPullback hg hgU) =
      (secPullback hg hgU).comp (secPullback hf hfU) := by
  rw [secPullback_comp hf hg hfU hgU, secPullback_comp hg hf hgU hfU]
  have hcongr : ∀ {g₁ g₂ : X ⟶ X} (heq : g₁ = g₂) (h1 : g₁ ≫ sX = sX) (h2 : g₂ ≫ sX = sX)
      (hu1 : U ≤ g₁ ⁻¹ᵁ U) (hu2 : U ≤ g₂ ⁻¹ᵁ U),
      secPullback h1 hu1 = secPullback h2 hu2 := by
    intro g₁ g₂ heq; subst heq; intro _ _ _ _; rfl
  exact hcongr hcomm _ _ _ _

omit [CharZero K] in
private lemma secPullback_pow_three_eq_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ X} (hf : f ≫ sX = sX) (hf3 : f ≫ f ≫ f = 𝟙 X)
    {U : X.Opens} (hle : U ≤ f ⁻¹ᵁ U) :
    (secPullback hf hle).comp ((secPullback hf hle).comp (secPullback hf hle)) =
      AlgHom.id K (Sec sX U) := by
  rw [secPullback_comp hf hf hle hle, secPullback_comp hf _ hle _]
  have hcongr : ∀ {g₁ g₂ : X ⟶ X} (hg : g₁ = g₂) (h1 : g₁ ≫ sX = sX) (h2 : g₂ ≫ sX = sX)
      (hu1 : U ≤ g₁ ⁻¹ᵁ U) (hu2 : U ≤ g₂ ⁻¹ᵁ U),
      secPullback h1 hu1 = secPullback h2 hu2 := by
    intro g₁ g₂ hg; subst hg; intro _ _ _ _; rfl
  exact (hcongr hf3 _ (Category.id_comp sX) _ (le_refl U)).trans (secPullback_id U (le_refl U))

omit [CharZero K] in
private lemma deRhamComplexMap_comm_of_algHom_comm {A : Type u} [CommRing A] [Algebra K A]
    (f g : A →ₐ[K] A) (h : f.comp g = g.comp f) :
    (deRhamComplexMap g).comp (deRhamComplexMap f) =
      (deRhamComplexMap f).comp (deRhamComplexMap g) := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap g p).comp (deRhamMap f p) = (deRhamMap f p).comp (deRhamMap g p)
    rw [← deRhamMap_comp, ← deRhamMap_comp, h]

omit [CharZero K] in
private lemma deRhamComplexMap_pow_three_eq_id {A : Type u} [CommRing A] [Algebra K A]
    (f : A →ₐ[K] A) (h : f.comp (f.comp f) = AlgHom.id K A) :
    (deRhamComplexMap f).comp ((deRhamComplexMap f).comp (deRhamComplexMap f)) =
      KChainMap.id (deRhamComplex K A) := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap f p).comp ((deRhamMap f p).comp (deRhamMap f p)) = LinearMap.id
    rw [← deRhamMap_comp, ← deRhamMap_comp, h, deRhamMap_id]

private lemma openTH_le_preimage_omega (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    openTH hH ≤ omegaTK K H hH ζ hζ ⁻¹ᵁ openTH hH := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded]

private lemma openTH_le_preimage_sigma (hH : H.IsHomogeneous 6) (hσH' : sigmaP3Poly K H = H) :
    openTH hH ≤ sigmaTK K H hH hσH' ⁻¹ᵁ openTH hH := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH, sigmaTK, Proj.map_preimage_basicOpen]
  have hfix : sigmaGraded K H hσH' (ofBaseGraded K H H) = ofBaseGraded K H H := by
    apply CubicExt.ext <;> simp [sigmaGraded, sigmaCubicAut, ofBaseGraded, CubicExt.ofBase, hσH']
  rw [hfix]

private lemma sigmaOpenTHAlg_comm_omega (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH' : sigmaP3Poly K H = H) :
    (sigmaOpenTHAlg hS hσH').comp (omegaOpenTHAlg hS ζ hζ) =
      (omegaOpenTHAlg hS ζ hζ).comp (sigmaOpenTHAlg hS hσH') := by
  dsimp only [sigmaOpenTHAlg, omegaOpenTHAlg]
  exact secPullback_comm_of_hom_comm
    (sigmaTK_comp_sT K H hS.isHomog hσH') (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH').symm
    (openTH_le_preimage_sigma hS.isHomog hσH') (openTH_le_preimage_omega hS.isHomog ζ hζ)

private lemma omegaOpenTHAlg_pow_three (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (omegaOpenTHAlg hS ζ hζ).comp ((omegaOpenTHAlg hS ζ hζ).comp (omegaOpenTHAlg hS ζ hζ)) =
      AlgHom.id K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)) := by
  dsimp only [omegaOpenTHAlg]
  exact secPullback_pow_three_eq_id (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (omegaTK_pow_three K H hS.isHomog ζ hζ) (openTH_le_preimage_omega hS.isHomog ζ hζ)

omit [CharZero K] in
private lemma mem_H_dR_eigen_of_comm {X : Scheme.{u}} [X.IsSeparated]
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
private lemma H_dR_pullback_comp_apply {X Y Z : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hfg : (f ≫ g) ≫ sZ = sX)
    (cX : Nonempty (FinAffineCover X)) (cY : Nonempty (FinAffineCover Y))
    (cZ : Nonempty (FinAffineCover Z)) (n : ℤ) (v : H_dR sZ cZ n) :
    H_dR_pullback hfg cX cZ n v =
      H_dR_pullback hf cX cY n (H_dR_pullback hg cY cZ n v) :=
  LinearMap.congr_fun (H_dR_pullback_comp hf hg cX cY cZ n) v

omit [CharZero K] in
private lemma eq_neg_iff_of_equiv {V U : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (W : Submodule K V) (T : V →ₗ[K] V) (S : U →ₗ[K] U)
    (e : W ≃ₗ[K] U) (x : W) (hTx : T x.1 ∈ W)
    (hcomm : e ⟨T x.1, hTx⟩ = S (e x)) :
    S (e x) = -(e x) ↔ T x.1 = -x.1 := by
  constructor
  · intro hx
    rw [← hcomm, ← map_neg] at hx
    exact congrArg Subtype.val (e.injective hx)
  · intro hx
    rw [← hcomm, ← map_neg]
    exact congrArg e (Subtype.ext hx)

/-- `σ`-equivariance of `globalCyclicZetaEquivEuler`:
when `σ(H) = H`, `globalCyclicZetaEquivEuler` intertwines `σ_T^*` on `H^n_{dR}(T/K)[ζ]` with
`sigmaEulerChain.mapH n` on `H^n(E•)`. -/
theorem globalCyclicZetaEquivEuler_sigma (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    let hσH' : sigmaP3Poly K H = H := sigmaP3Poly_eq_of_sigmaPoly hσH
    let σT := H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH')
      (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n
    let hσx : σT x.1 ∈ H_dR_cyclic_zeta hS.isHomog ζ hζ n :=
      mem_H_dR_eigen_of_comm (tkHasFinAffineCover K H hS.isHomog)
        (omegaTK_comp_sT K H hS.isHomog ζ hζ) (sigmaTK_comp_sT K H hS.isHomog hσH')
        (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH') ζ n x.2
    globalCyclicZetaEquivEuler hS ζ hζ n ⟨σT x.1, hσx⟩ =
      (sigmaEulerChain H hS.isHomog hσH).mapH n (globalCyclicZetaEquivEuler hS ζ hζ n x) := by
  intro hσH' σT hσx
  have hσ_open := H_dR_cyclic_zeta_equiv_open_sigma hS ζ hζ hσH' n x
  have hσ_chain_comm := deRhamComplexMap_comm_of_algHom_comm (sigmaOpenTHAlg hS hσH') (omegaOpenTHAlg hS ζ hζ)
    (sigmaOpenTHAlg_comm_omega hS ζ hζ hσH')
  let σEig := eigenChainMap (ωC := deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))
    (ωD := deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))
    (deRhamComplexMap (sigmaOpenTHAlg hS hσH')) hσ_chain_comm ζ
  have hincl_inj : Function.Injective ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n) := by
    intro a b hab
    have hω3 := deRhamComplexMap_pow_three_eq_id (omegaOpenTHAlg hS ζ hζ) (omegaOpenTHAlg_pow_three hS ζ hζ)
    exact (eigenComplex_H_equiv_ker (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) hω3 ζ (zeta_cube hζ) n).injective
      (Subtype.ext hab)
  have hopen_eq : H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩ =
      σEig.mapH n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x) :=
    hincl_inj (hσ_open.trans (eigenIncl_mapH_eigenChainMap
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ))
      (deRhamComplexMap (sigmaOpenTHAlg hS hσH')) hσ_chain_comm ζ n
      (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x)).symm)
  have hchain_eq : (openZetaToEulerChain hS ζ hζ).comp σEig =
      (sigmaEulerChain H hS.isHomog hσH).comp (openZetaToEulerChain hS ζ hζ) := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => by change (0 : PUnit) = (0 : PUnit); rfl
    | ofNat p => exact LinearMap.ext fun ω => openZetaToEulerChain_sigma hS ζ hζ hσH p ω _
  change (openZetaToEulerChain hS ζ hζ).mapH n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩) =
    (sigmaEulerChain H hS.isHomog hσH).mapH n
      ((openZetaToEulerChain hS ζ hζ).mapH n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x))
  exact (congrArg ((openZetaToEulerChain hS ζ hζ).mapH n) hopen_eq).trans
    (mapH_comm_of_chain_comm (openZetaToEulerChain hS ζ hζ) σEig (sigmaEulerChain H hS.isHomog hσH)
      hchain_eq n (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x))

/-- Restriction compatibility to any separated open subscheme `A₀ ⟶ openTH`:
`globalCyclicZetaEquivEuler` is induced by `H_dR_pullback (openTH.ι)`, hence pulling back
`x ∈ H^n_{dR}(T/K)[ζ]` along `j₀ ≫ openTH.ι` agrees with pulling back the corresponding
class on `openTH`. -/
theorem globalCyclicZetaEquivEuler_res_open (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n)
    {A₀ : Scheme.{u}} [A₀.IsSeparated] {sA₀ : A₀ ⟶ Spec (CommRingCat.of K)}
    (cA₀ : Nonempty (FinAffineCover A₀))
    (j₀ : A₀ ⟶ (openTH hS.isHomog).toScheme) (hj₀ : j₀ ≫ sTH hS.isHomog = sA₀) :
    H_dR_pullback (f := j₀ ≫ (openTH hS.isHomog).ι) (by rw [Category.assoc]; exact hj₀)
        cA₀ (tkHasFinAffineCover K H hS.isHomog) n x.1 =
      H_dR_pullback hj₀ cA₀ (openTHHasFinAffineCover hS.isHomog) n
        (openTH_H_dR_equiv hS n
          ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
            (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
            (((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv n).symm
              (globalCyclicZetaEquivEuler hS ζ hζ n x)))) := by
  dsimp only [globalCyclicZetaEquivEuler]
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open hS ζ hζ n x]
  exact H_dR_pullback_comp_apply hj₀ rfl (by rw [Category.assoc]; exact hj₀)
    cA₀ (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1

private lemma global_sigma_eq_neg_iff (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    (sigmaEulerChain H hS.isHomog hσH).mapH n (globalCyclicZetaEquivEuler hS ζ hζ n x) =
        -(globalCyclicZetaEquivEuler hS ζ hζ n x) ↔
      H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1 = -x.1 :=
  eq_neg_iff_of_equiv (H_dR_cyclic_zeta hS.isHomog ζ hζ n)
    (H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
      (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n)
    ((sigmaEulerChain H hS.isHomog hσH).mapH n) (globalCyclicZetaEquivEuler hS ζ hζ n) x
    (mem_H_dR_eigen_of_comm (tkHasFinAffineCover K H hS.isHomog)
      (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
      (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ (sigmaP3Poly_eq_of_sigmaPoly hσH)) ζ n x.2)
    (globalCyclicZetaEquivEuler_sigma hS ζ hζ hσH n x)

/-- Membership in `global_sigmaOddH3` is equivalent to `σ_T^*(x) = -x` in `H^3_{dR}(T/K)`. -/
theorem mem_global_sigmaOddH3_iff (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :
    x ∈ global_sigmaOddH3 hS ζ hζ hσH ↔
      H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) 3 x.1 = -x.1 :=
  (mem_global_sigmaOddH3_iff_euler hS ζ hζ hσH x).trans
    ((mem_sigmaOddH3_iff H hS.isHomog hσH (globalCyclicZetaEquivEuler hS ζ hζ 3 x)).trans
      (global_sigma_eq_neg_iff hS ζ hζ hσH 3 x))

end GlobalFinalProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsGlobalFinalProp.{u} where
  globalCyclicZetaEquivEuler_res_open := @FptGriffithsSurj.globalCyclicZetaEquivEuler_res_open.{u}
  mem_global_sigmaOddH3_iff := @FptGriffithsSurj.mem_global_sigmaOddH3_iff.{u}
