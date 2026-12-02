-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethScheme_theorems
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:22:15.434177+00:00
-- url     : https://prove2.me/submissions/434fbe48-3058-4563-82b0-220659694b2d

import Definitions.hex_f4.hex_16.Def_HodgeComputerFormal_CechDeRham_KunnethScheme
import Definitions.hex_a5.hex_b7.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section CrossProductProof

variable {K : Type u} [CommRing K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

section HomProof

variable {X' Y' P' : Scheme.{u}} {sX' : X' ⟶ Spec (CommRingCat.of K)}
  {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
  {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}

lemma KProdHom.pr₁_natural (F : KProdHom D' D)
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)) :
    (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
        (F.cover_le U' U V' V ρU hρU ρV hρV)).comp (D.pr₁ U V) =
      (D'.pr₁ U' V').comp (pullbackChainMap F.hX U' U ρU hρU) := by
  have h1 := pullbackChainMap_comp F.hP D.h₁ (D'.cover U' V') (D.cover U V) U (prodIdx ρU ρV)
    (F.cover_le U' U V' V ρU hρU ρV hρV) KProdData.coverFst (D.cover_le_fst U V)
  have h2 := pullbackChainMap_comp D'.h₁ F.hX (D'.cover U' V') U' U KProdData.coverFst
    (D'.cover_le_fst U' V') ρU hρU
  have hidx : (KProdData.coverFst ∘ prodIdx ρU ρV : Fin (D'.cover U' V').m → Fin U.m) =
      ρU ∘ KProdData.coverFst :=
    funext fun k => coverFst_prodIdx ρU ρV k
  exact h1.trans ((pullbackChainMap_congr F.h₁ _ _ (D'.cover U' V') U hidx _ _).trans h2.symm)

lemma KProdHom.pr₂_natural (F : KProdHom D' D)
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)) :
    (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
        (F.cover_le U' U V' V ρU hρU ρV hρV)).comp (D.pr₂ U V) =
      (D'.pr₂ U' V').comp (pullbackChainMap F.hY V' V ρV hρV) := by
  have h1 := pullbackChainMap_comp F.hP D.h₂ (D'.cover U' V') (D.cover U V) V (prodIdx ρU ρV)
    (F.cover_le U' U V' V ρU hρU ρV hρV) KProdData.coverSnd (D.cover_le_snd U V)
  have h2 := pullbackChainMap_comp D'.h₂ F.hY (D'.cover U' V') V' V KProdData.coverSnd
    (D'.cover_le_snd U' V') ρV hρV
  have hidx : (KProdData.coverSnd ∘ prodIdx ρU ρV : Fin (D'.cover U' V').m → Fin V.m) =
      ρV ∘ KProdData.coverSnd :=
    funext fun k => coverSnd_prodIdx ρU ρV k
  exact h1.trans ((pullbackChainMap_congr F.h₂ _ _ (D'.cover U' V') V hidx _ _).trans h2.symm)

/-- **Naturality of the external cross product** under morphisms of product data. -/
theorem kunnethChainMap_natural (F : KProdHom D' D)
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)) :
    (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
        (F.cover_le U' U V' V ρU hρU ρV hρV)).comp (kunnethChainMap D U V) =
      (kunnethChainMap D' U' V').comp
        (tensorChainMap (pullbackChainMap F.hX U' U ρU hρU) (pullbackChainMap F.hY V' V ρV hρV)) := by
  have hcup := cechCupChainMap_pullback F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
    (F.cover_le U' U V' V ρU hρU ρV hρV)
  have e1 := F.pr₁_natural U' U V' V ρU hρU ρV hρV
  have e2 := F.pr₂_natural U' U V' V ρU hρU ρV hρV
  calc (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
          (F.cover_le U' U V' V ρU hρU ρV hρV)).comp (kunnethChainMap D U V)
      = ((pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
          (F.cover_le U' U V' V ρU hρU ρV hρV)).comp (cechCupChainMap sP (D.cover U V))).comp
          (tensorChainMap (D.pr₁ U V) (D.pr₂ U V)) := (KChainMap.comp_assoc _ _ _).symm
    _ = (cechCupChainMap sP' (D'.cover U' V')).comp
          ((tensorChainMap (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
            (F.cover_le U' U V' V ρU hρU ρV hρV))
            (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
            (F.cover_le U' U V' V ρU hρU ρV hρV))).comp
          (tensorChainMap (D.pr₁ U V) (D.pr₂ U V))) := by
        rw [hcup, KChainMap.comp_assoc]
    _ = (cechCupChainMap sP' (D'.cover U' V')).comp
          (tensorChainMap ((D'.pr₁ U' V').comp (pullbackChainMap F.hX U' U ρU hρU))
            ((D'.pr₂ U' V').comp (pullbackChainMap F.hY V' V ρV hρV))) := by
        rw [← tensorChainMap_comp, e1, e2]
    _ = (kunnethChainMap D' U' V').comp
          (tensorChainMap (pullbackChainMap F.hX U' U ρU hρU) (pullbackChainMap F.hY V' V ρV hρV)) := by
        rw [tensorChainMap_comp]
        exact (KChainMap.comp_assoc _ _ _).symm

end HomProof

lemma cechDeRhamAug_pullback {X' : Scheme.{u}} {sX' : X' ⟶ Spec (CommRingCat.of K)}
    {f : X' ⟶ X} (hf : f ≫ sX = sX') (U' : FinAffineCover X') (U : FinAffineCover X)
    (ρ : Fin U'.m → Fin U.m) (hρ : ∀ i, U'.open_ i ≤ f ⁻¹ᵁ U.open_ (ρ i)) :
    (pullbackChainMap hf U' U ρ hρ).comp (cechDeRhamAug sX U) =
      (cechDeRhamAug sX' U').comp (deRhamComplexMap (secPullback hf (le_preimage_top f ⊤))) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun ω => ?_
    funext p q h α
    cases q with
    | zero =>
      have hp : m = p := by have := h.down; omega
      subst hp
      change deRhamMap (secPullback hf _) m (deRhamMap (secRes sX _) m ω) =
        deRhamMap (secRes sX' _) m (deRhamMap (secPullback hf (le_preimage_top f ⊤)) m ω)
      refine (deRhamMap_comp_apply _ _ m ω).symm.trans (Eq.trans ?_ (deRhamMap_comp_apply _ _ m ω))
      refine congrArg (fun φ => deRhamMap φ m ω) ?_
      ext a
      change (X.presheaf.map _ ≫ f.appLE _ _ _).hom a = (f.appLE _ _ _ ≫ X'.presheaf.map _).hom a
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    | succ q' =>
      change deRhamMap (secPullback hf _) p 0 = 0
      exact map_zero _

/-- `deRhamTensorMap K f g` factors through the wedge product on the target. -/
lemma deRhamTensorMap_id_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] (f : A →ₐ[K] C) (g : B →ₐ[K] C) :
    (deRhamTensorMap K (AlgHom.id K C) (AlgHom.id K C)).comp
        (tensorChainMap (deRhamComplexMap f) (deRhamComplexMap g)) = deRhamTensorMap K f g := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (z : (tensorBicomplex (deRhamComplex K A) (deRhamComplex K B)).totObj m) => ?_
    change deRhamTensorMapFun K (AlgHom.id K C) (AlgHom.id K C) m
        (tensorChainMapFun (deRhamComplexMap f) (deRhamComplexMap g) m z) =
      deRhamTensorMapFun K f g m z
    dsimp only [deRhamTensorMapFun, tensorChainMapFun, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hL : (deRhamTensorPiece K (AlgHom.id K C) (AlgHom.id K C) p.1 (m - p.1) m (by omega)).comp
        (TensorProduct.map (deRhamMap f p.1) (deRhamMap g (m - p.1))) =
        deRhamTensorPiece K f g p.1 (m - p.1) m (by omega) := by
      refine TensorProduct.ext' fun α β => Subtype.ext ?_
      change (deRhamMap (AlgHom.id K C) p.1 (deRhamMap f p.1 α)).1 *
          (deRhamMap (AlgHom.id K C) (m - p.1) (deRhamMap g (m - p.1) β)).1 =
        (deRhamMap f p.1 α).1 * (deRhamMap g (m - p.1) β).1
      rw [deRhamMap_id, deRhamMap_id]; rfl
    exact LinearMap.congr_fun hL (z p.1 (m - p.1) ⟨by omega⟩)

end CrossProductProof

section AffineBase

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

/-- The rectangle over `⊤ × ⊤` is all of `P`. -/
lemma prodRect_top_top (D : KProdData sX sY sP) : prodRect D.π₁ D.π₂ ⊤ ⊤ = ⊤ := by
  apply Opens.ext; ext x
  simp [prodRect]

lemma KProdData.isAffine (D : KProdData sX sY sP) [IsAffine X] [IsAffine Y] : IsAffine P := by
  have h := D.rect_affine (isAffineOpen_top X) (isAffineOpen_top Y)
  rw [prodRect_top_top] at h
  have : IsAffine (⊤ : P.Opens) := h
  exact IsAffine.of_isIso (Scheme.topIso P).inv

/-- For affine `X`, `Y`, `Γ(X) ⊗_K Γ(Y) → Γ(P)` is bijective. -/
lemma KProdData.lift_top_bijective (D : KProdData sX sY sP) [IsAffine X] [IsAffine Y] :
    Function.Bijective (Algebra.TensorProduct.lift
      (secPullback D.h₁ (le_preimage_top D.π₁ ⊤))
      (secPullback D.h₂ (le_preimage_top D.π₂ ⊤))
      (fun _ _ => Commute.all _ _)) := by
  have hR := D.rect_bij (isAffineOpen_top X) (isAffineOpen_top Y)
  have hle : prodRect D.π₁ D.π₂ ⊤ ⊤ ≤ (⊤ : P.Opens) := le_top
  have hge : (⊤ : P.Opens) ≤ prodRect D.π₁ D.π₂ ⊤ ⊤ := (prodRect_top_top D).ge
  -- `secRes sP hle` is an algebra isomorphism with inverse `secRes sP hge`.
  have hres : Function.Bijective (secRes sP hle) := by
    refine ⟨Function.LeftInverse.injective (g := secRes sP hge) fun a => ?_,
      Function.RightInverse.surjective (g := secRes sP hge) fun a => ?_⟩
    · change ((secRes sP hge).comp (secRes sP hle)) a = a
      rw [secRes_comp, secRes_id]; rfl
    · change ((secRes sP hle).comp (secRes sP hge)) a = a
      rw [secRes_comp, secRes_id]; rfl
  have hcomp : (secRes sP hle).comp (Algebra.TensorProduct.lift
      (secPullback D.h₁ (le_preimage_top D.π₁ ⊤))
      (secPullback D.h₂ (le_preimage_top D.π₂ ⊤))
      (fun _ _ => Commute.all _ _)) =
      Algebra.TensorProduct.lift
        (secPullback D.h₁ (prodRect_le_fst D.π₁ D.π₂ ⊤ ⊤))
        (secPullback D.h₂ (prodRect_le_snd D.π₁ D.π₂ ⊤ ⊤))
        (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext
    · ext a
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change (D.π₁.appLE ⊤ ⊤ _ ≫ P.presheaf.map _).hom a = (D.π₁.appLE ⊤ _ _).hom a
      rw [Scheme.Hom.appLE_map]
    · ext b
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one,
        one_mul]
      change (D.π₂.appLE ⊤ ⊤ _ ≫ P.presheaf.map _).hom b = (D.π₂.appLE ⊤ _ _).hom b
      rw [Scheme.Hom.appLE_map]
  rw [← hcomp] at hR
  exact (Function.Bijective.of_comp_iff' hres _).mp hR

/-- **Affine base case of Künneth:** for affine `X`, `Y` and any finite affine covers,
the external cross product is a quasi-isomorphism. -/
theorem kunnethChainMap_isQuasiIso_affine [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) [IsAffine X] [IsAffine Y]
    (U : FinAffineCover X) (V : FinAffineCover Y) : (kunnethChainMap D U V).IsQuasiIso := by
  have : IsAffine P := D.isAffine
  let f := secPullback D.h₁ (le_preimage_top D.π₁ ⊤)
  let g := secPullback D.h₂ (le_preimage_top D.π₂ ⊤)
  have hsq : (kunnethChainMap D U V).comp
      (tensorChainMap (cechDeRhamAug sX U) (cechDeRhamAug sY V)) =
      (cechDeRhamAug sP (D.cover U V)).comp (deRhamTensorMap K f g) := by
    unfold kunnethChainMap KProdData.pr₁ KProdData.pr₂
    rw [KChainMap.comp_assoc, ← tensorChainMap_comp, cechDeRhamAug_pullback,
      cechDeRhamAug_pullback, tensorChainMap_comp, ← KChainMap.comp_assoc,
      cechCupChainMap_aug, KChainMap.comp_assoc, deRhamTensorMap_id_comp]
  have hA : (tensorChainMap (cechDeRhamAug sX U) (cechDeRhamAug sY V)).IsQuasiIso :=
    tensorChainMap_isQuasiIso (deRhamComplex_isNatSupported _) (deRhamComplex_isNatSupported _)
      (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V)
      (cechDeRhamAug_isQuasiIso sX U) (cechDeRhamAug_isQuasiIso sY V)
  have hR : ((cechDeRhamAug sP (D.cover U V)).comp (deRhamTensorMap K f g)).IsQuasiIso :=
    (cechDeRhamAug_isQuasiIso sP (D.cover U V)).comp
      (deRhamTensorMap_isQuasiIso K f g D.lift_top_bijective)
  rw [← hsq] at hR
  exact KChainMap.isQuasiIso_of_comp_right hR hA

end AffineBase

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethSchemeBundle.{u} where
  kunnethChainMap_natural := fun {_} _ {_ _ _ _ _ _ _ _ _ _ _ _ _ _} F U' U V' V ρU hρU ρV hρV =>
    HodgeComputer.CechDeRham.kunnethChainMap_natural.{u} F U' U V' V ρU hρU ρV hρV
  kunnethChainMap_isQuasiIso_affine := fun {_} _ {_ _ _ _ _ _ _ _ _} D _ _ U V =>
    HodgeComputer.CechDeRham.kunnethChainMap_isQuasiIso_affine.{u} D U V
