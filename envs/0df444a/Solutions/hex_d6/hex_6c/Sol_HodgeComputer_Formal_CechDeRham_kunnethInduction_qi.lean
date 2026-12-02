-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethInduction_qi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:29:35.817689+00:00
-- url     : https://prove2.me/submissions/a553fdf0-12a3-4f28-9989-b0354eed7719

import Definitions.hex_9b.hex_f2.Def_HodgeComputerFormal_CechDeRham_KunnethInduction
import Definitions.hex_a5.hex_b7.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI
import Definitions.hex_26.hex_59.Def_HodgeComputerFormal_CechDeRham_SupportExcisionAPI
import Theorems.hex_99.hex_2e.Thm_HodgeComputer_Formal_CechDeRham_kunnethInduction_right

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [Field K]

private lemma kunnethChainMap_isQuasiIso_iff {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y) :
    (kunnethChainMap D U₁ V₁).IsQuasiIso ↔ (kunnethChainMap D U₂ V₂).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethInduction_right.{u}.kunnethChainMap_isQuasiIso_iff D U₁ U₂ V₁ V₂

private lemma isAffine_of_cover_zero {X : Scheme.{u}} (U : FinAffineCover X) (hm : U.m = 0) :
    IsAffine X :=
  HodgeComputer.Formal.CechDeRham.kunnethInduction_right.{u}.isAffine_of_cover_zero U hm

private lemma isAffine_of_cover_one {X : Scheme.{u}} (U : FinAffineCover X) (hm : U.m = 1) :
    IsAffine X :=
  HodgeComputer.Formal.CechDeRham.kunnethInduction_right.{u}.isAffine_of_cover_one U hm

private lemma kunnethChainMap_isQuasiIso_affine_left
    {X : Scheme.{u}} [X.IsSeparated] [IsAffine X] {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : FinAffineCover X) (n : ℕ) {Y P : Scheme.{u}} [Y.IsSeparated] [P.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (V : FinAffineCover Y) (hm : V.m = n) :
    (kunnethChainMap D U V).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethInduction_right.{u}.kunnethChainMap_isQuasiIso_affine_left U n D V hm

section LeftExcisionProof

variable {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

def prodExcisionQuadLeft (D : KProdData sX sY sP) {U₁ U₂ : X.Opens}
    (Q : ExcisionCoverQuad U₁ U₂) (V : FinAffineCover Y) :
    ExcisionCoverQuad (D.π₁ ⁻¹ᵁ U₁) (D.π₁ ⁻¹ᵁ U₂) where
  CovX := D.cover Q.CovX V
  CovU := (D.restrictLeft U₁).cover Q.CovU V
  CovV := (D.restrictLeft U₂).cover Q.CovV V
  CovUV := (D.restrictLeft (U₁ ⊓ U₂)).cover Q.CovUV V
  ρX := prodIdx Q.ρX id
  hρX := (KProdHom.ofRestrictLeft D U₁).cover_le Q.CovU Q.CovX V V Q.ρX Q.hρX id (fun _ => le_refl _)
  ρV := prodIdx Q.ρV id
  hρV := (KProdHom.ofRestrictLeftLE D (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).cover_le Q.CovUV Q.CovV V V
    Q.ρV Q.hρV id (fun _ => le_refl _)
  πV := prodIdx Q.πV id
  hπV := (KProdHom.ofRestrictLeft D U₂).cover_le Q.CovV Q.CovX V V Q.πV Q.hπV id (fun _ => le_refl _)
  πUV := prodIdx Q.πUV id
  hπUV := (KProdHom.ofRestrictLeftLE D (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).cover_le Q.CovUV Q.CovU V V
    Q.πUV Q.hπUV id (fun _ => le_refl _)
  hidx := by
    funext k
    change prodIdx Q.πV id (prodIdx Q.ρV id k) = prodIdx Q.ρX id (prodIdx Q.πUV id k)
    simp only [prodIdx, KProdData.coverFst, KProdData.coverSnd, Equiv.symm_apply_apply, id_eq]
    exact congrArg finProdFinEquiv (Prod.ext (congrFun Q.hidx (finProdFinEquiv.symm k).1) rfl)

omit [Y.IsSeparated] in
/-- **Left Mayer–Vietoris step for Künneth:** if `U₁ ⊔ U₂ = ⊤` on `X` and `kunnethChainMap` is a
quasi-iso on `U₁`, `U₂`, and `U₁ ⊓ U₂` (against `V` on `Y`), then it is a quasi-iso on `X`. -/
theorem kunnethChainMap_isQuasiIso_of_excision_left (D : KProdData sX sY sP)
    {U₁ U₂ : X.Opens} (hUV : U₁ ⊔ U₂ = ⊤) (Q : ExcisionCoverQuad U₁ U₂) (V : FinAffineCover Y)
    (h1 : (kunnethChainMap (D.restrictLeft U₁) Q.CovU V).IsQuasiIso)
    (h2 : (kunnethChainMap (D.restrictLeft U₂) Q.CovV V).IsQuasiIso)
    (h12 : (kunnethChainMap (D.restrictLeft (U₁ ⊓ U₂)) Q.CovUV V).IsQuasiIso) :
    (kunnethChainMap D Q.CovX V).IsQuasiIso := by
  let QP := prodExcisionQuadLeft D Q V
  have hUV_P : (D.π₁ ⁻¹ᵁ U₁) ⊔ (D.π₁ ⁻¹ᵁ U₂) = ⊤ := by
    apply Opens.ext; ext x
    change D.π₁ x ∈ U₁ ∨ D.π₁ x ∈ U₂ ↔ True
    have hx : D.π₁ x ∈ U₁ ⊔ U₂ := by rw [hUV]; trivial
    simpa [Opens.mem_sup] using hx
  have hexX := Q.isQuasiIso_of_sup_eq_top sX hUV
  have hexP := QP.isQuasiIso_of_sup_eq_top sP hUV_P
  let rX := pullbackChainMap (f := U₁.ι) (sY := sX) rfl Q.CovU Q.CovX Q.ρX Q.hρX
  let sX_V := pullbackChainMap (f := U₂.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV
  let rX' := pullbackChainMap (f := X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) (sY := U₂.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovV Q.ρV Q.hρV
  let sX₁ := pullbackChainMap (f := X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) (sY := U₁.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV
  have hsqX : rX'.comp sX_V = sX₁.comp rX := Q.comm_sq sX
  have hsqA : (tensorChainMap rX' (KChainMap.id (cechDeRhamComplex sY V))).comp
      (tensorChainMap sX_V (KChainMap.id (cechDeRhamComplex sY V))) =
      (tensorChainMap sX₁ (KChainMap.id (cechDeRhamComplex sY V))).comp
        (tensorChainMap rX (KChainMap.id (cechDeRhamComplex sY V))) := by
    rw [← tensorChainMap_comp, ← tensorChainMap_comp, hsqX]
  have hexA := tensor_excision_left (C := cechDeRhamComplex sY V) hsqX
    (cechDeRhamComplex_isNatSupported sX Q.CovX)
    (cechDeRhamComplex_isNatSupported (U₁.ι ≫ sX) Q.CovU)
    (cechDeRhamComplex_isNatSupported (U₂.ι ≫ sX) Q.CovV)
    (cechDeRhamComplex_isNatSupported ((U₁ ⊓ U₂).ι ≫ sX) Q.CovUV)
    (cechDeRhamComplex_isNatSupported sY V) hsqA hexX
  have hnat_id : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sA' sY sP'} {D₂' : KProdData sB' sY sQ'}
      (F : KProdHom D₁' D₂') (hFY : F.fY = 𝟙 Y)
      (CA : FinAffineCover A') (CB : FinAffineCover B')
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fX ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover CA V) (D₂'.cover CB V) (prodIdx ρ id)
        (F.cover_le CA CB V V ρ hρ id (by intro j; rw [hFY]; exact le_refl _))).comp
        (kunnethChainMap D₂' CB V) =
      (kunnethChainMap D₁' CA V).comp
        (tensorChainMap (pullbackChainMap F.hX CA CB ρ hρ)
          (KChainMap.id (cechDeRhamComplex sY V))) := by
    intro A' B' P' Q' sA' sB' sP' sQ' D₁' D₂' F hFY CA CB ρ hρ
    have hn := kunnethChainMap_natural F CA CB V V ρ hρ id (by intro j; rw [hFY]; exact le_refl _)
    have hid : pullbackChainMap F.hY V V id (by intro j; rw [hFY]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sY V) := by
      have h1 := pullbackChainMap_congr hFY F.hY (Category.id_comp sY) V V rfl
        (by intro j; rw [hFY]; exact le_refl _) (fun _ => le_refl _)
      exact h1.trans (refinementMap_id sY V)
    rw [hid] at hn
    exact hn
  exact KChainMap.isQuasiIso_of_mv hsqA (QP.comm_sq sP)
    (kunnethChainMap D Q.CovX V)
    (kunnethChainMap (D.restrictLeft U₁) Q.CovU V)
    (kunnethChainMap (D.restrictLeft U₂) Q.CovV V)
    (kunnethChainMap (D.restrictLeft (U₁ ⊓ U₂)) Q.CovUV V)
    (hnat_id (KProdHom.ofRestrictLeft D U₁) rfl Q.CovU Q.CovX Q.ρX Q.hρX)
    (hnat_id (KProdHom.ofRestrictLeft D U₂) rfl Q.CovV Q.CovX Q.πV Q.hπV)
    (hnat_id (KProdHom.ofRestrictLeftLE D inf_le_right) rfl Q.CovUV Q.CovV Q.ρV Q.hρV)
    (hnat_id (KProdHom.ofRestrictLeftLE D inf_le_left) rfl Q.CovUV Q.CovU Q.πUV Q.hπUV)
    hexA hexP h1 h2 h12

/-- **Left induction on `U.m`:** fix a separated `K`-scheme `Y` and cover `V`. If
`kunnethChainMap` is a quasi-iso whenever `X` is affine, then it is a quasi-iso for ALL separated
`X` and ALL finite affine covers `U` of `X`! -/
theorem kunnethChainMap_isQuasiIso_left_induct
    {Y : Scheme.{u}} [Y.IsSeparated] {sY : Y ⟶ Spec (CommRingCat.of K)} (V : FinAffineCover Y)
    (hBase : ∀ {X P : Scheme.{u}} [X.IsSeparated] [P.IsSeparated] [IsAffine X]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
      (D : KProdData sX sY sP) (U : FinAffineCover X),
      (kunnethChainMap D U V).IsQuasiIso) :
    ∀ (n : ℕ) {X P : Scheme.{u}} [X.IsSeparated] [P.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
      (D : KProdData sX sY sP) (U : FinAffineCover X),
      U.m = n → (kunnethChainMap D U V).IsQuasiIso := by
  intro n
  induction n with
  | zero =>
    intro X P _ _ sX sP D U hm
    have : IsAffine X := isAffine_of_cover_zero U hm
    exact hBase D U
  | succ m ih =>
    intro X P _ _ sX sP D U hm
    cases m with
    | zero =>
      have : IsAffine X := isAffine_of_cover_one U hm
      exact hBase D U
    | succ m' =>
      let U₁ : X.Opens := ⨆ i : Fin (m' + 1), U.open_ (Fin.cast (by omega) i.castSucc)
      let U₂ : X.Opens := U.open_ (Fin.cast (by omega) (Fin.last (m' + 1)))
      have hU₂_aff : IsAffineOpen U₂ := U.isAffine _
      have hUV : U₁ ⊔ U₂ = ⊤ := by
        rw [← U.covers]
        refine le_antisymm (by rw [U.covers]; exact le_top) (iSup_le fun i => ?_)
        have hi : i = Fin.cast (by omega) (Fin.cast (by omega) i : Fin (m' + 1 + 1)) := by
          ext; rfl
        rw [hi]
        generalize (Fin.cast (by omega) i : Fin (m' + 1 + 1)) = j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact le_sup_right
        · exact (le_iSup (fun k : Fin (m' + 1) => U.open_ (Fin.cast (by omega) k.castSucc)) k).trans
            le_sup_left
      let CovU₁ : FinAffineCover U₁.toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => U.open_ (Fin.cast (by omega) i.castSucc))
        (fun i => le_iSup (fun j : Fin (m' + 1) => U.open_ (Fin.cast (by omega) j.castSucc)) i)
        (fun i => U.isAffine _) rfl
      let CovU₂ : FinAffineCover U₂.toScheme := FinAffineCover.ofIsAffineOpen hU₂_aff
      let CovU₁₂ : FinAffineCover (U₁ ⊓ U₂).toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => U.open_ (Fin.cast (by omega) i.castSucc) ⊓ U₂)
        (fun i => le_inf (inf_le_left.trans
          (le_iSup (fun j : Fin (m' + 1) => U.open_ (Fin.cast (by omega) j.castSucc)) i)) inf_le_right)
        (fun i => (U.isAffine _).inf hU₂_aff)
        (by
          apply Opens.ext; ext x
          change x ∈ ⨆ i : Fin (m' + 1), U.open_ (Fin.cast (by omega) i.castSucc) ⊓ U₂ ↔
            x ∈ U₁ ⊓ U₂
          simp only [U₁, Opens.mem_iSup, Opens.mem_inf]
          exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, h2⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, h2⟩⟩)
      let Q := ExcisionCoverQuad.ofCovers hUV CovU₁ CovU₂
      have h1 : (kunnethChainMap (D.restrictLeft U₁) Q.CovU V).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictLeft U₁) CovU₁ Q.CovU V V).mp
          (ih (D.restrictLeft U₁) CovU₁ rfl)
      have : IsAffine U₂.toScheme := hU₂_aff
      have h2 : (kunnethChainMap (D.restrictLeft U₂) Q.CovV V).IsQuasiIso :=
        hBase (D.restrictLeft U₂) Q.CovV
      have h12 : (kunnethChainMap (D.restrictLeft (U₁ ⊓ U₂)) Q.CovUV V).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictLeft (U₁ ⊓ U₂)) CovU₁₂ Q.CovUV V V).mp
          (ih (D.restrictLeft (U₁ ⊓ U₂)) CovU₁₂ rfl)
      exact (kunnethChainMap_isQuasiIso_iff D Q.CovX U V V).mp
        (kunnethChainMap_isQuasiIso_of_excision_left D hUV Q V h1 h2 h12)

end LeftExcisionProof

theorem kunnethChainMap_isQuasiIso {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y) :
    (kunnethChainMap D U V).IsQuasiIso :=
  kunnethChainMap_isQuasiIso_left_induct V
    (fun D' U' => kunnethChainMap_isQuasiIso_affine_left U' V.m D' V rfl)
    U.m D U rfl

end HodgeComputer.CechDeRham

end

universe u

theorem solution {K : Type u} [Field K]
    {X Y P : AlgebraicGeometry.Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of K))}
    {sY : Y ⟶ AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of K))}
    {sP : P ⟶ AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of K))}
    (D : HodgeComputer.CechDeRham.KProdData sX sY sP)
    (U : HodgeComputer.CechDeRham.FinAffineCover X)
    (V : HodgeComputer.CechDeRham.FinAffineCover Y) :
    (HodgeComputer.CechDeRham.kunnethChainMap D U V).IsQuasiIso :=
  HodgeComputer.CechDeRham.kunnethChainMap_isQuasiIso.{u} D U V
