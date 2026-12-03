-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extAux
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:50:01.484751+00:00
-- url     : https://prove2.me/submissions/00f6bfca-1f7c-4dfa-8834-8a3c94ee6f14

import Definitions.hex_b1.hex_64.Def_HodgeComputerFPT_PurityGlobal_ExtAux

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham

namespace FptPurityGlobal

private lemma H_dR_support_to_H_dR_iso_aux {K' : Type} [CommRing K'] {X₁ X₂ U₁ U₂ : Scheme.{0}}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K')} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K')}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    {fX : X₁ ⟶ X₂} {fU : U₁ ⟶ U₂} (hfX : fX ≫ sX₂ = sX₁) (hfU : fU ≫ sU₂ = sU₁)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂))
    (CovX₁ : FinAffineCover X₁) (CovX₂ : FinAffineCover X₂)
    (CovU₁ : FinAffineCover U₁) (CovU₂ : FinAffineCover U₂)
    (ρX : Fin CovX₁.m → Fin CovX₂.m) (hρX : ∀ i, CovX₁.open_ i ≤ fX ⁻¹ᵁ CovX₂.open_ (ρX i))
    (ρU : Fin CovU₁.m → Fin CovU₂.m) (hρU : ∀ i, CovU₁.open_ i ≤ fU ⁻¹ᵁ CovU₂.open_ (ρU i))
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j₁ ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j₂ ⁻¹ᵁ CovX₂.open_ (ρ₂ i))
    (hsq_chain : (pullbackChainMap hj₁ CovU₁ CovX₁ ρ₁ hρ₁).comp (pullbackChainMap hfX CovX₁ CovX₂ ρX hρX) =
      (pullbackChainMap hfU CovU₁ CovU₂ ρU hρU).comp (pullbackChainMap hj₂ CovU₂ CovX₂ ρ₂ hρ₂))
    (hq : (KComplex.fibMap (pullbackChainMap hfX CovX₁ CovX₂ ρX hρX)
      (pullbackChainMap hfU CovU₁ CovU₂ ρU hρU) hsq_chain).IsQuasiIso)
    (n : ℤ) (z : H_dR_support hj₂ hX₂ hU₂ n) :
    H_dR_support_to_H_dR hj₁ hX₁ hU₁ n
        (((H_dR_support_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n).symm.trans
          ((hq.equiv n).trans (H_dR_support_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₁ hρ₁ n))) z) =
      H_dR_pullback hfX hX₁ hX₂ n (H_dR_support_to_H_dR hj₂ hX₂ hU₂ n z) := by
  let e2 := H_dR_support_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n
  let pX := pullbackChainMap hfX CovX₁ CovX₂ ρX hρX
  let pU := pullbackChainMap hfU CovU₁ CovU₂ ρU hρU
  set z' := e2.symm z
  have hz : e2 z' = z := e2.apply_symm_apply z
  rw [← hz]
  have hstep : (((H_dR_support_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n).symm.trans
      ((hq.equiv n).trans (H_dR_support_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₁ hρ₁ n))) (e2 z')) =
      H_dR_support_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₁ hρ₁ n
        ((KComplex.fibMap pX pU hsq_chain).mapH n z') :=
    congrArg (fun t => H_dR_support_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₁ hρ₁ n
      ((KComplex.fibMap pX pU hsq_chain).mapH n t)) (e2.symm_apply_apply z')
  rw [hstep]
  refine (H_dR_support_to_H_dR_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₁ hρ₁ n _).trans ?_
  rw [H_dR_support_to_H_dR_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n z',
    H_dR_pullback_eq_pullbackChainMap hfX hX₁ hX₂ CovX₁ CovX₂ ρX hρX n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact KComplex.fibMap_proj_mapH pX pU hsq_chain n z'

lemma H_dR_support_to_H_dR_iso {K' : Type} [CommRing K'] {X₁ X₂ U₁ U₂ : Scheme.{0}}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K')} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K')}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    (z : H_dR_support hj₂ hX₂ hU₂ n) :
    H_dR_support_to_H_dR hj₁ hX₁ hU₁ n
        (H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z) =
      H_dR_pullback heX hX₁ hX₂ n (H_dR_support_to_H_dR hj₂ hX₂ hU₂ n z) := by
  unfold H_dR_support_iso
  exact H_dR_support_to_H_dR_iso_aux hj₁ hj₂ heX heU hX₁ hX₂ hU₁ hU₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n z

lemma H_dR_support_to_H_dR_iso_refl {K' : Type} [CommRing K'] {X U₁ U₂ : Scheme.{0}}
    [X.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
    {j₁ : U₁ ⟶ X} {j₂ : U₂ ⟶ X} (hj₁ : j₁ ≫ sX = sU₁) (hj₂ : j₂ ≫ sX = sU₂)
    (eU : U₁ ≅ U₂) (heU : eU.hom ≫ sU₂ = sU₁) (hsq : eU.hom ≫ j₂ = j₁ ≫ (Iso.refl X).hom)
    (hX : Nonempty (FinAffineCover X)) (hU₁ : Nonempty (FinAffineCover U₁))
    (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    (z : H_dR_support hj₂ hX hU₂ n) :
    H_dR_support_to_H_dR hj₁ hX hU₁ n
        (H_dR_support_iso hj₁ hj₂ (Iso.refl X) eU (Category.id_comp _) heU hsq hX hX hU₁ hU₂ n z) =
      H_dR_support_to_H_dR hj₂ hX hU₂ n z := by
  have h := H_dR_support_to_H_dR_iso hj₁ hj₂ (Iso.refl X) eU (Category.id_comp _) heU hsq hX hX hU₁ hU₂ n z
  rw [H_dR_pullback_id] at h
  exact h

lemma H_dR_support_to_H_dR_restrict_iso_refl {K' : Type} [CommRing K'] {X U W : Scheme.{0}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')} {sU : U ⟶ Spec (CommRingCat.of K')}
    {sW : W ⟶ Spec (CommRingCat.of K')}
    {jU : U ⟶ X} {jW : W ⟶ U} {jXW : W ⟶ X}
    (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW) (hjXW : jXW ≫ sX = sW)
    (hsq : (Iso.refl W).hom ≫ jXW = (jW ≫ jU) ≫ (Iso.refl X).hom)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (hbij : Function.Bijective (H_dR_support_restrict hjU hjW hX hU hW n))
    (z : H_dR_support hjXW hX hW n) :
    H_dR_support_to_H_dR hjW hU hW n
        (((H_dR_support_iso (by rw [Category.assoc, hjU, hjW]) hjXW
            (Iso.refl X) (Iso.refl W) (Category.id_comp _) (Category.id_comp _)
            hsq hX hX hW hW n).trans
          (LinearEquiv.ofBijective (H_dR_support_restrict hjU hjW hX hU hW n) hbij)) z) =
      H_dR_pullback hjU hU hX n (H_dR_support_to_H_dR hjXW hX hW n z) := by
  dsimp only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
  rw [H_dR_support_to_H_dR_restrict]
  congr 1
  exact H_dR_support_to_H_dR_iso_refl (by rw [Category.assoc, hjU, hjW]) hjXW
    (Iso.refl W) (Category.id_comp _) hsq hX hW hW n z

private lemma H_dR_support_to_H_dR_excision_aux {K' : Type} [CommRing K'] {X : Scheme.{0}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K')) {U V : X.Opens} (Q : ExcisionCoverQuad U V)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) (z' : (supportComplex (j := U.ι) (sX := sX) rfl Q.CovX Q.CovU Q.ρX Q.hρX).H n) :
    H_dR_support_to_H_dR (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n
        (H_dR_support_equiv (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov Q.CovV Q.CovUV Q.ρV Q.hρV n
          ((Q.map sX).mapH n z')) =
      H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
        (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n
          (H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n z')) := by
  rw [H_dR_support_to_H_dR_equiv (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov Q.CovV Q.CovUV Q.ρV Q.hρV n,
    H_dR_support_to_H_dR_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n,
    H_dR_pullback_eq_pullbackChainMap (f := V.ι) (sY := sX) rfl hV hX Q.CovV Q.CovX Q.πV Q.hπV n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact KComplex.fibMap_proj_mapH
    (pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV) _ (Q.comm_sq sX) n z'

lemma H_dR_support_to_H_dR_excision {K' : Type} [CommRing K'] {X : Scheme.{0}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K')) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (n : ℤ) (z : H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) :
    H_dR_support_to_H_dR (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n
        (H_dR_support_excision sX hUV hX hU hV hUVcov n z) =
      H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
        (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n z) := by
  dsimp only [H_dR_support_excision, LinearEquiv.trans_apply,
    KChainMap.IsQuasiIso.equiv, LinearEquiv.ofBijective_apply]
  generalize hQ : ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV) = Q
  clear hQ
  let e1 := H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n
  exact (H_dR_support_to_H_dR_excision_aux sX Q hX hU hV hUVcov n (e1.symm z)).trans
    (congrArg (fun t => H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
      (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n t)) (e1.apply_symm_apply z))

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalExtAuxBundle where
  H_dR_support_to_H_dR_iso := FptPurityGlobal.H_dR_support_to_H_dR_iso
  H_dR_support_to_H_dR_iso_refl := FptPurityGlobal.H_dR_support_to_H_dR_iso_refl
  H_dR_support_to_H_dR_restrict_iso_refl := FptPurityGlobal.H_dR_support_to_H_dR_restrict_iso_refl
  H_dR_support_to_H_dR_excision := FptPurityGlobal.H_dR_support_to_H_dR_excision
