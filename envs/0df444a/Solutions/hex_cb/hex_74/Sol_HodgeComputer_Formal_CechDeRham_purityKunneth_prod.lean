-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.purityKunneth_prod
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:35:49.313244+00:00
-- url     : https://prove2.me/submissions/9f2fb99c-5a0f-46e4-b26b-2edad6a0d374

import Definitions.hex_f0.hex_97.Def_HodgeComputerFormal_CechDeRham_PurityKunneth
import Theorems.hex_63.hex_5d.Thm_HodgeComputer_Formal_CechDeRham_purityKunneth_openUnion_vanish
import Theorems.hex_6c.hex_25.Thm_HodgeComputer_Formal_CechDeRham_purityKunneth_homAlg

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section ProdHelpers

variable {K : Type u} [CommRing K]

private lemma H_subsingleton_of_qis {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hφ : φ.IsQuasiIso) (n : ℤ) (hA : Subsingleton (A.H n)) : Subsingleton (B.H n) :=
  @Equiv.subsingleton _ _ (hφ.equiv n).symm.toEquiv hA

private lemma fib_fibMap_vanish_of_qis_cube
    {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : KComplex.{u, v} K}
    {fA : KChainMap A₁ A₂} {fB : KChainMap B₁ B₂}
    {fC : KChainMap C₁ C₂} {fD : KChainMap D₁ D₂}
    {g₁ : KChainMap A₁ B₁} {g₂ : KChainMap A₂ B₂}
    {h₁ : KChainMap C₁ D₁} {h₂ : KChainMap C₂ D₂}
    {k₁ : KChainMap A₁ C₁} {k₂ : KChainMap A₂ C₂}
    {l₁ : KChainMap B₁ D₁} {l₂ : KChainMap B₂ D₂}
    (hsq_AB : fB.comp g₁ = g₂.comp fA)
    (hsq_CD : fD.comp h₁ = h₂.comp fC)
    (hsq_AC : fC.comp k₁ = k₂.comp fA)
    (hsq_BD : fD.comp l₁ = l₂.comp fB)
    (hsq_1 : h₁.comp k₁ = l₁.comp g₁)
    (hsq_2 : h₂.comp k₂ = l₂.comp g₂)
    (hk₁ : k₁.IsQuasiIso) (hk₂ : k₂.IsQuasiIso)
    (hl₁ : l₁.IsQuasiIso) (hl₂ : l₂.IsQuasiIso)
    (n : ℤ)
    (hvan : Subsingleton ((KComplex.fib (KComplex.fibMap g₁ g₂ hsq_AB)).H n)) :
    Subsingleton ((KComplex.fib (KComplex.fibMap h₁ h₂ hsq_CD)).H n) := by
  let κ_top := KComplex.fibMap k₁ k₂ hsq_AC
  let κ_bot := KComplex.fibMap l₁ l₂ hsq_BD
  have hsq_κ : (KComplex.fibMap h₁ h₂ hsq_CD).comp κ_top =
      κ_bot.comp (KComplex.fibMap g₁ g₂ hsq_AB) := by
    apply KChainMap.ext; intro d
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f d) hsq_1) p.1
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) hsq_2) p.2
  exact H_subsingleton_of_qis (KComplex.fibMap κ_top κ_bot hsq_κ)
    (KComplex.fibMap_isQuasiIso κ_top κ_bot hsq_κ
      (KComplex.fibMap_isQuasiIso k₁ k₂ hsq_AC hk₁ hk₂)
      (KComplex.fibMap_isQuasiIso l₁ l₂ hsq_BD hl₁ hl₂))
    n hvan

private lemma pullbackChainMap_sq_eq {A B₁ B₂ C : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB₁ : B₁ ⟶ Spec (CommRingCat.of K)}
    {sB₂ : B₂ ⟶ Spec (CommRingCat.of K)} {sC : C ⟶ Spec (CommRingCat.of K)}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (hf₁ : f₁ ≫ sB₁ = sA) (hg₁ : g₁ ≫ sC = sB₁)
    (hf₂ : f₂ ≫ sB₂ = sA) (hg₂ : g₂ ≫ sC = sB₂)
    (hmor : f₁ ≫ g₁ = f₂ ≫ g₂)
    (CovA : FinAffineCover A) (CovB₁ : FinAffineCover B₁) (CovB₂ : FinAffineCover B₂)
    (CovC : FinAffineCover C)
    (ρ₁ : Fin CovA.m → Fin CovB₁.m) (hρ₁ : ∀ i, CovA.open_ i ≤ f₁ ⁻¹ᵁ CovB₁.open_ (ρ₁ i))
    (σ₁ : Fin CovB₁.m → Fin CovC.m) (hσ₁ : ∀ i, CovB₁.open_ i ≤ g₁ ⁻¹ᵁ CovC.open_ (σ₁ i))
    (ρ₂ : Fin CovA.m → Fin CovB₂.m) (hρ₂ : ∀ i, CovA.open_ i ≤ f₂ ⁻¹ᵁ CovB₂.open_ (ρ₂ i))
    (σ₂ : Fin CovB₂.m → Fin CovC.m) (hσ₂ : ∀ i, CovB₂.open_ i ≤ g₂ ⁻¹ᵁ CovC.open_ (σ₂ i))
    (hidx : σ₁ ∘ ρ₁ = σ₂ ∘ ρ₂) :
    (pullbackChainMap hf₁ CovA CovB₁ ρ₁ hρ₁).comp (pullbackChainMap hg₁ CovB₁ CovC σ₁ hσ₁) =
      (pullbackChainMap hf₂ CovA CovB₂ ρ₂ hρ₂).comp (pullbackChainMap hg₂ CovB₂ CovC σ₂ hσ₂) := by
  rw [pullbackChainMap_comp, pullbackChainMap_comp]
  exact pullbackChainMap_congr hmor _ _ CovA CovC hidx _ _

/-- Equality of a `pullbackChainMap` composed with a `refinementMap` and a single `pullbackChainMap`. -/
private lemma pullbackChainMap_comp_refinement {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {f : A ⟶ B} (hf : f ≫ sB = sA)
    (CovA : FinAffineCover A) (CovB CovB' : FinAffineCover B)
    (ρ : Fin CovA.m → Fin CovB'.m) (hρ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB'.open_ (ρ i))
    (r : Fin CovB'.m → Fin CovB.m) (hr : ∀ i, CovB'.open_ i ≤ CovB.open_ (r i))
    (ρ₀ : Fin CovA.m → Fin CovB.m) (hρ₀ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB.open_ (ρ₀ i))
    (hidx : r ∘ ρ = ρ₀) :
    (pullbackChainMap hf CovA CovB' ρ hρ).comp (refinementMap sB CovB CovB' r hr) =
      pullbackChainMap hf CovA CovB ρ₀ hρ₀ := by
  refine (pullbackChainMap_comp hf (Category.id_comp sB) CovA CovB' CovB ρ hρ r
    (fun j => hr j)).trans ?_
  exact pullbackChainMap_congr (Category.comp_id f) _ hf CovA CovB hidx _ hρ₀

end ProdHelpers

section ProdSupportVanish

variable {K : Type u} [Field K]

/-- Helper: `KProdHom` from `((D.restrictLeft U).restrictRight V)` to `(D.restrictRight V)` along
`U.ι × id_V`. -/
private def prodHom_restrictLeftRight_to_right {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (f₂ : ((D.restrictLeft U).π₂ ⁻¹ᵁ V).toScheme ⟶ (D.π₂ ⁻¹ᵁ V).toScheme)
    (hf₂ : f₂ ≫ (D.π₂ ⁻¹ᵁ V).ι = ((D.restrictLeft U).π₂ ⁻¹ᵁ V).ι ≫ (D.π₁ ⁻¹ᵁ U).ι) :
    KProdHom ((D.restrictLeft U).restrictRight V) (D.restrictRight V) where
  fX := U.ι
  fY := 𝟙 V.toScheme
  fP := f₂
  hX := rfl
  hY := Category.id_comp _
  hP := by rw [← Category.assoc, hf₂, Category.assoc]
  h₁ := by
    change f₂ ≫ (D.π₂ ⁻¹ᵁ V).ι ≫ D.π₁ =
      (((D.restrictLeft U).π₂ ⁻¹ᵁ V).ι ≫ (D.restrictLeft U).π₁) ≫ U.ι
    rw [← Category.assoc, hf₂, Category.assoc, Category.assoc, D.restrictLeft_π₁_ι U]
  h₂ := by
    rw [Category.comp_id, ← cancel_mono V.ι, Category.assoc, D.restrictRight_π₂_ι V,
      ← Category.assoc, hf₂, (D.restrictLeft U).restrictRight_π₂_ι V, D.restrictLeft_π₂,
      Category.assoc]

/-- **Product Support Vanishing:** Over a field `K`, for separated `K`-schemes `X, Y, P` with
product data `D : KProdData sX sY sP` and opens `U ⊆ X`, `V ⊆ Y`, if `H^p_{X \ U}(X) = 0` for
`p < a` and `H^q_{Y \ V}(Y) = 0` for `q < b`, then `H^n_{(X \ U) × (Y \ V)}(P) = 0` for all
`n < a + b`. -/
theorem H_dR_support_vanish_prod {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (hU : Nonempty (FinAffineCover U.toScheme)) (hV : Nonempty (FinAffineCover V.toScheme))
    (hW : Nonempty (FinAffineCover (prodComplementOpen D.π₁ D.π₂ U V).toScheme))
    (a b : ℤ)
    (hUa : ∀ p : ℤ, p < a → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p))
    (hVb : ∀ q : ℤ, q < b → Subsingleton (H_dR_support (j := V.ι) (sX := sY) rfl hY hV q)) :
    ∀ n : ℤ, n < a + b →
      Subsingleton (H_dR_support (j := (prodComplementOpen D.π₁ D.π₂ U V).ι) (sX := sP) rfl hP hW n) := by
  -- Step 1: Pick compatible finite affine covers `(CovX, CovU, ρU)` and `(CovY, CovV, ρV)`.
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU U.ι CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let CovY := Classical.choice hY
  let exV := FinAffineCover.exists_refining_preimage hV V.ι CovY
  let CovV := exV.choose
  let ρV := exV.choose_spec.choose
  let hρV := exV.choose_spec.choose_spec
  let rX := pullbackChainMap (f := U.ι) (sY := sX) rfl CovU CovX ρU hρU
  let rY := pullbackChainMap (f := V.ι) (sY := sY) rfl CovV CovY ρV hρV
  have hFX_van : ∀ p : ℤ, p < a → Subsingleton ((KComplex.fib rX).H p) := fun p hp =>
    @Equiv.subsingleton _ _
      (H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU CovX CovU ρU hρU p).toEquiv (hUa p hp)
  have hFY_van : ∀ q : ℤ, q < b → Subsingleton ((KComplex.fib rY).H q) := fun q hq =>
    @Equiv.subsingleton _ _
      (H_dR_support_equiv (j := V.ι) (sX := sY) rfl hY hV CovY CovV ρV hρV q).toEquiv (hVb q hq)
  -- Step 2: Tensor square & vanishing of `Fib(ψ_tens)` below `a + b`.
  have hsq_tens :
      (tensorChainMap rX (KChainMap.id (cechDeRhamComplex (V.ι ≫ sY) CovV))).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX CovX)) rY) =
      (tensorChainMap (KChainMap.id (cechDeRhamComplex (U.ι ≫ sX) CovU)) rY).comp
        (tensorChainMap rX (KChainMap.id (cechDeRhamComplex sY CovY))) := by
    rw [← tensorChainMap_comp, ← tensorChainMap_comp, KChainMap.comp_id, KChainMap.id_comp,
      KChainMap.id_comp, KChainMap.comp_id]
  have hψ_tens_van := fun (n : ℤ) (hn : n < a + b) =>
    HodgeComputer.Formal.CechDeRham.purityKunneth_homAlg.{u, u} rX rY
      (cechDeRhamComplex_isNatSupported sX CovX) (cechDeRhamComplex_isNatSupported (U.ι ≫ sX) CovU)
      (cechDeRhamComplex_isNatSupported sY CovY) (cechDeRhamComplex_isNatSupported (V.ι ≫ sY) CovV)
      hsq_tens a b hFX_van hFY_van n hn
  -- Step 3: Geometric product square on `P`, `W₁ = π₁ ⁻¹ᵁ U`, `W₂ = π₂ ⁻¹ᵁ V`, `W₁₂ = W₁ ∩ W₂`.
  let W₁ : P.Opens := D.π₁ ⁻¹ᵁ U
  let W₂ : P.Opens := D.π₂ ⁻¹ᵁ V
  let W : P.Opens := prodComplementOpen D.π₁ D.π₂ U V
  let D₁ := D.restrictLeft U
  let D₂ := D.restrictRight V
  let D₁₂ := D₁.restrictRight V
  let W₁₂_op : W₁.toScheme.Opens := D₁.π₂ ⁻¹ᵁ V
  have hW₁₂_range : (W₁₂_op.ι ≫ W₁.ι).opensRange = W₁ ⊓ W₂ := by
    have hpre : W₁₂_op = W₁.ι ⁻¹ᵁ W₂ := rfl
    rw [hpre, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  let e₁₂_inf : W₁₂_op.toScheme ≅ (W₁ ⊓ W₂).toScheme :=
    IsOpenImmersion.isoOfRangeEq (W₁₂_op.ι ≫ W₁.ι) (W₁ ⊓ W₂).ι (by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hW₁₂_range,
        Scheme.Opens.opensRange_ι])
  let f₂ : W₁₂_op.toScheme ⟶ W₂.toScheme :=
    e₁₂_inf.hom ≫ P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)
  have hf₂_open : IsOpenImmersion f₂ := inferInstance
  have hf₂_P : f₂ ≫ W₂.ι = W₁₂_op.ι ≫ W₁.ι := by
    change (e₁₂_inf.hom ≫ P.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)) ≫ W₂.ι = _
    rw [Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let F₁ : KProdHom D₁ D := KProdHom.ofRestrictLeft D U
  let F₂ : KProdHom D₂ D := KProdHom.ofRestrictRight D V
  let F₁₂_1 : KProdHom D₁₂ D₁ := KProdHom.ofRestrictRight D₁ V
  let F₁₂_2 : KProdHom D₁₂ D₂ := prodHom_restrictLeftRight_to_right D U V f₂ hf₂_P
  let CovP := D.cover CovX CovY
  let CovW₁ := D₁.cover CovU CovY
  let CovW₂ := D₂.cover CovX CovV
  let CovW₁₂ := D₁₂.cover CovU CovV
  let ρ₁P : Fin CovW₁.m → Fin CovP.m := prodIdx ρU id
  let ρ₂P : Fin CovW₂.m → Fin CovP.m := prodIdx id ρV
  let ρ₁₂_1 : Fin CovW₁₂.m → Fin CovW₁.m := prodIdx id ρV
  let ρ₁₂_2 : Fin CovW₁₂.m → Fin CovW₂.m := prodIdx ρU id
  have hρ₁P : ∀ k, CovW₁.open_ k ≤ W₁.ι ⁻¹ᵁ CovP.open_ (ρ₁P k) :=
    F₁.cover_le CovU CovX CovY CovY ρU hρU id (fun _ => le_refl _)
  have hρ₂P : ∀ k, CovW₂.open_ k ≤ W₂.ι ⁻¹ᵁ CovP.open_ (ρ₂P k) :=
    F₂.cover_le CovX CovX CovV CovY id (fun _ => le_refl _) ρV hρV
  have hρ₁₂_1 : ∀ k, CovW₁₂.open_ k ≤ W₁₂_op.ι ⁻¹ᵁ CovW₁.open_ (ρ₁₂_1 k) :=
    F₁₂_1.cover_le CovU CovU CovV CovY id (fun _ => le_refl _) ρV hρV
  have hρ₁₂_2 : ∀ k, CovW₁₂.open_ k ≤ f₂ ⁻¹ᵁ CovW₂.open_ (ρ₁₂_2 k) :=
    F₁₂_2.cover_le CovU CovX CovV CovV ρU hρU id (fun _ => le_refl _)
  have hidx_prod : ρ₂P ∘ ρ₁₂_2 = ρ₁P ∘ ρ₁₂_1 := by
    funext k
    simp only [Function.comp_apply, ρ₁P, ρ₂P, ρ₁₂_1, ρ₁₂_2, prodIdx, KProdData.coverFst,
      KProdData.coverSnd, Equiv.symm_apply_apply, id_eq]
  have hsq_P :
      (pullbackChainMap (f := f₂) (sY := W₂.ι ≫ sP)
          (by rw [← Category.assoc, hf₂_P, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2).comp
        (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P) =
      (pullbackChainMap (f := W₁₂_op.ι) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1).comp
        (pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P) :=
    pullbackChainMap_sq_eq _ _ _ _ hf₂_P CovW₁₂ CovW₂ CovW₁ CovP _ _ _ _ _ _ _ _ hidx_prod
  -- Transfer vanishing from `Fib(ψ_tens)` to `Fib(ψ_P)` via Künneth quasi-isomorphisms.
  have hnat_L : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {Y₀ : Scheme.{u}} {sY₀ : Y₀ ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sA' sY₀ sP'} {D₂' : KProdData sB' sY₀ sQ'}
      (F : KProdHom D₁' D₂') (hFY : F.fY = 𝟙 Y₀)
      (CA : FinAffineCover A') (CB : FinAffineCover B') (CY₀ : FinAffineCover Y₀)
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fX ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover CA CY₀) (D₂'.cover CB CY₀) (prodIdx ρ id)
        (F.cover_le CA CB CY₀ CY₀ ρ hρ id (by intro j; rw [hFY]; exact le_refl _))).comp
        (kunnethChainMap D₂' CB CY₀) =
      (kunnethChainMap D₁' CA CY₀).comp
        (tensorChainMap (pullbackChainMap F.hX CA CB ρ hρ)
          (KChainMap.id (cechDeRhamComplex sY₀ CY₀))) := by
    intro A' B' P' Q' sA' sB' sP' sQ' Y₀ sY₀ D₁' D₂' F hFY CA CB CY₀ ρ hρ
    have hn := kunnethChainMap_natural F CA CB CY₀ CY₀ ρ hρ id (by intro j; rw [hFY]; exact le_refl _)
    have hid : pullbackChainMap F.hY CY₀ CY₀ id (by intro j; rw [hFY]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sY₀ CY₀) :=
      (pullbackChainMap_congr hFY F.hY (Category.id_comp sY₀) CY₀ CY₀ rfl _ _).trans
        (refinementMap_id sY₀ CY₀)
    rw [hid] at hn; exact hn
  have hnat_R : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {X₀ : Scheme.{u}} {sX₀ : X₀ ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sX₀ sA' sP'} {D₂' : KProdData sX₀ sB' sQ'}
      (F : KProdHom D₁' D₂') (hFX : F.fX = 𝟙 X₀)
      (CX₀ : FinAffineCover X₀) (CA : FinAffineCover A') (CB : FinAffineCover B')
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fY ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover CX₀ CA) (D₂'.cover CX₀ CB) (prodIdx id ρ)
        (F.cover_le CX₀ CX₀ CA CB id (by intro i; rw [hFX]; exact le_refl _) ρ hρ)).comp
        (kunnethChainMap D₂' CX₀ CB) =
      (kunnethChainMap D₁' CX₀ CA).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX₀ CX₀))
          (pullbackChainMap F.hY CA CB ρ hρ)) := by
    intro A' B' P' Q' sA' sB' sP' sQ' X₀ sX₀ D₁' D₂' F hFX CX₀ CA CB ρ hρ
    have hn := kunnethChainMap_natural F CX₀ CX₀ CA CB id (by intro i; rw [hFX]; exact le_refl _) ρ hρ
    have hid : pullbackChainMap F.hX CX₀ CX₀ id (by intro i; rw [hFX]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sX₀ CX₀) :=
      (pullbackChainMap_congr hFX F.hX (Category.id_comp sX₀) CX₀ CX₀ rfl _ _).trans
        (refinementMap_id sX₀ CX₀)
    rw [hid] at hn; exact hn
  have hκ1 :
      (pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P).comp
        (kunnethChainMap D CovX CovY) =
      (kunnethChainMap D₁ CovU CovY).comp
        (tensorChainMap rX (KChainMap.id (cechDeRhamComplex sY CovY))) :=
    hnat_L F₁ rfl CovU CovX CovY ρU hρU
  have hκ2 :
      (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P).comp
        (kunnethChainMap D CovX CovY) =
      (kunnethChainMap D₂ CovX CovV).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX CovX)) rY) :=
    hnat_R F₂ rfl CovX CovV CovY ρV hρV
  have hκ12_1 :
      (pullbackChainMap (f := W₁₂_op.ι) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1).comp
        (kunnethChainMap D₁ CovU CovY) =
      (kunnethChainMap D₁₂ CovU CovV).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex (U.ι ≫ sX) CovU)) rY) :=
    hnat_R F₁₂_1 rfl CovU CovV CovY ρV hρV
  have hκ12_2 :
      (pullbackChainMap (f := f₂) (sY := W₂.ι ≫ sP)
          (by rw [← Category.assoc, hf₂_P, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2).comp
        (kunnethChainMap D₂ CovX CovV) =
      (kunnethChainMap D₁₂ CovU CovV).comp
        (tensorChainMap rX (KChainMap.id (cechDeRhamComplex (V.ι ≫ sY) CovV))) :=
    hnat_L F₁₂_2 rfl CovU CovX CovV ρU hρU
  -- Step 4: Conclude via 3-block excision and octahedral vanishing on `W = W₁ ⊔ W₂`.
  intro n hn
  exact HodgeComputer.Formal.CechDeRham.purityKunneth_openUnion_vanish.{u} sP W₁ W₂ W₁₂_op.ι f₂ hf₂_P hW₁₂_range hP hW
    CovP CovW₁ CovW₂ CovW₁₂ ρ₁P hρ₁P ρ₂P hρ₂P ρ₁₂_1 hρ₁₂_1 ρ₁₂_2 hρ₁₂_2
    hidx_prod hsq_P n
    (fib_fibMap_vanish_of_qis_cube hsq_tens hsq_P hκ1 hκ12_2 hκ2 hκ12_1
      (kunnethChainMap_isQuasiIso D CovX CovY)
      (kunnethChainMap_isQuasiIso D₁ CovU CovY)
      (kunnethChainMap_isQuasiIso D₂ CovX CovV)
      (kunnethChainMap_isQuasiIso D₁₂ CovU CovV)
      n (hψ_tens_van n hn))

end ProdSupportVanish

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.PurityKunnethProdProp.{u} :=
  @HodgeComputer.CechDeRham.H_dR_support_vanish_prod.{u}
