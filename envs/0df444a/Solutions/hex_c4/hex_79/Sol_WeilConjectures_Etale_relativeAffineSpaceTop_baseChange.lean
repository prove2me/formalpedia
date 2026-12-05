-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineSpaceTop_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:08.306591+00:00
-- url     : https://prove2.me/submissions/6d87183b-e5c9-4051-aa5c-458702d3a362

import Mathlib
import Definitions.hex_fe.hex_74.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineSpaceTopHeavy
import Theorems.hex_b0.hex_12.Thm_WeilConjectures_Etale_P1_baseChange_isPullback
import Theorems.hex_7a.hex_de.Thm_WeilConjectures_Etale_higherShriekConstSourceIso_baseChange
import Theorems.hex_cb.hex_29.Thm_WeilConjectures_Etale_relativeAffineTopPoint_baseChange
import Theorems.hex_5c.hex_79.Thm_WeilConjectures_Etale_relativeAffineTopStep_baseChange
import Theorems.hex_0c.hex_81.Thm_WeilConjectures_Etale_relativePolynomialSuccIso_isPullback
import Theorems.hex_4e.hex_95.Thm_WeilConjectures_Etale_relativePolynomialZeroIso_isPullback
import Theorems.hex_f1.hex_69.Thm_WeilConjectures_Etale_RelativeModel_relativePolynomialModel_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineSpaceTop_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineSpaceTop relativeAffineTopPoint relativeAffineTopStep higherShriekConstSourceIso relativePolynomialSuccIso relativePolynomialZeroIso relativePolynomialModel relativePolynomialModel_locallyProjective Model)
open WeilConjectures.PoincareDuality (CurveTr.Lseq)

namespace WeilConjectures.Etale.BC7

private theorem transport_abstract {𝒟 : Type*} [Category* 𝒟] {o0 o1 o2 o3 r1 e1 : 𝒟}
    {ai : o0 ⟶ o1} {a : o1 ⟶ o0} {X : o1 ⟶ o2} {cv : o2 ⟶ o3} {L : o0 ⟶ r1} {hi : r1 ⟶ e1}
    {X' : e1 ⟶ o3} {Le : o1 ⟶ e1} {hh : e1 ⟶ r1}
    (ha : ai ≫ a = 𝟙 _) (hhh : hh ≫ hi = 𝟙 _) (S : a ≫ L = Le ≫ hh)
    (hX : X ≫ cv = Le ≫ X') :
    ai ≫ X ≫ cv = L ≫ hi ≫ X' := by
  calc ai ≫ X ≫ cv = ai ≫ Le ≫ (hh ≫ hi) ≫ X' := by rw [hX, hhh, Category.id_comp]
    _ = (ai ≫ a) ≫ L ≫ hi ≫ X' := by
        simp only [Category.assoc]
        rw [reassoc_of% S]
    _ = L ≫ hi ≫ X' := by rw [ha, Category.id_comp]

private theorem zero_abstract {𝒟 : Type*} [Category* 𝒟] {o0 o1 o2 o3 r1 e1 : 𝒟}
    {ai : o0 ⟶ o1} {a : o1 ⟶ o0} {X : o1 ⟶ o2} {cv : o2 ⟶ o3} {L : o0 ⟶ r1} {hi : r1 ⟶ e1}
    {X' : e1 ⟶ o3} {Le : o1 ⟶ e1} {hh : e1 ⟶ r1} {Le' : o1 ⟶ e1}
    (ha : ai ≫ a = 𝟙 _) (hhh : hh ≫ hi = 𝟙 _) (S : a ≫ L = Le ≫ hh)
    (hP : X ≫ cv = Le' ≫ X') (hL : Le' = Le) :
    ai ≫ X ≫ cv = L ≫ hi ≫ X' :=
  transport_abstract ha hhh S (by rw [hP, hL])

private theorem succ_abstract {𝒟 : Type*} [Category* 𝒟] {o0 o1 o2 o3 o4 r1 e1 d1 : 𝒟}
    {ai : o0 ⟶ o1} {a : o1 ⟶ o0} {T : o1 ⟶ o2} {I : o2 ⟶ o3} {cv : o3 ⟶ o4} {L : o0 ⟶ r1}
    {hi : r1 ⟶ e1} {T' : e1 ⟶ d1} {I' : d1 ⟶ o4} {Le : o1 ⟶ e1} {hh : e1 ⟶ r1} {Ld : o2 ⟶ d1}
    {Le' : o1 ⟶ e1}
    (ha : ai ≫ a = 𝟙 _) (hhh : hh ≫ hi = 𝟙 _) (S : a ≫ L = Le ≫ hh)
    (St : T ≫ Ld = Le' ≫ T') (hL : Le' = Le) (IH : I ≫ cv = Ld ≫ I') :
    ai ≫ T ≫ I ≫ cv = L ≫ hi ≫ T' ≫ I' := by
  have := transport_abstract (X := T ≫ I) (X' := T' ≫ I') ha hhh S
    (by rw [Category.assoc, IH, reassoc_of% St, hL])
  simpa only [Category.assoc] using this

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)

private theorem h0 (A : Type) [CommRing A]
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))))) :
    ((relativePolynomialZeroIso A).hom ≫ C.j) ≫ C.p = 𝟙 _ := by
  rw [Category.assoc, C.fac]
  exact WeilConjectures.PoincareDuality.TraceFK.relativePolynomialZeroIso_over A

private theorem hs (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A] (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (d + 1)) A))))) :
    ((relativePolynomialSuccIso A d).hom ≫ C.j) ≫ C.p =
      ((P1.ιU (MvPolynomial (Fin d) A) ≫ P1.π (MvPolynomial (Fin d) A)) ≫
        (relativePolynomialModel K A d).j) ≫ (relativePolynomialModel K A d).p := by
  rw [Category.assoc, C.fac, Category.assoc, Category.assoc, (relativePolynomialModel K A d).fac]
  exact WeilConjectures.PoincareDuality.TraceFK.relativePolynomialSuccIso_over A d

set_option backward.isDefEq.respectTransparency.types false in

private theorem ast_zero (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A)))))
    (hC : LocallyProjective K C.p) :
    relativeAffineSpaceTop ℓ hℓ A 0 C hC =
      (higherShriekConstSourceIso ℓ (relativePolynomialZeroIso A) C.j C.p 0).symm ≪≫
        relativeAffineTopPoint ℓ _ C.p (h0 A C) := rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem ast_succ (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (d + 1)) A)))))
    (hC : LocallyProjective K C.p)
    [SmoothOfRelativeDimension d ((relativePolynomialModel K A d).j ≫ (relativePolynomialModel K A d).p)] :
    relativeAffineSpaceTop ℓ hℓ A (d + 1) C hC =
      (higherShriekConstSourceIso ℓ (relativePolynomialSuccIso A d) C.j C.p (2 * (d + 1))).symm ≪≫
        relativeAffineTopStep ℓ hℓ A (MvPolynomial (Fin d) A) ((relativePolynomialSuccIso A d).hom ≫ C.j) C.p
          (relativePolynomialModel K A d).j (relativePolynomialModel K A d).p hC
          (relativePolynomialModel_locallyProjective K A d) (hs K A d C) d ≪≫
        relativeAffineSpaceTop ℓ hℓ A d (relativePolynomialModel K A d)
          (relativePolynomialModel_locallyProjective K A d) := rfl

private def φB {A A' : Type} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A'] (φ : A →ₐ[K] A')
    (d : ℕ) : MvPolynomial (Fin d) A →ₐ[K] MvPolynomial (Fin d) A' :=
  AlgHom.mk (MvPolynomial.map (σ := Fin d) φ.toRingHom) (fun r => by
    simp)

end WeilConjectures.Etale.BC7

namespace WeilConjectures.Etale

open BC7

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The top trace of relative affine space commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →ₐ[K] A') (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A')))))
    (hC' : LocallyProjective K C'.p) {vP : C'.P ⟶ C.P}
    (hJ : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) C'.j C.j vP)
    (hP : IsPullback vP C'.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ C.j C.p C'.j C'.p hJ hP (2 * d)).app ν ≫
        (relativeAffineSpaceTop ℓ hℓ A' d C' hC').hom.app ν := by
  induction d with
  | zero =>
    rw [ast_zero ℓ hℓ A C hC, ast_zero ℓ hℓ A' C' hC']
    have hE := relativePolynomialZeroIso_isPullback φ.toRingHom
    have S := higherShriekConstSourceIso_baseChange ℓ (relativePolynomialZeroIso A)
      (relativePolynomialZeroIso A') C.j C'.j C.p C'.p hE hJ hP 0 ν
    have Pp := relativeAffineTopPoint_baseChange ℓ ((relativePolynomialZeroIso A).hom ≫ C.j) C.p (h0 A C)
      ((relativePolynomialZeroIso A').hom ≫ C'.j) C'.p (h0 A' C') (hE.paste_vert hJ) hP ν
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
      Category.assoc]
    refine zero_abstract ?_ (Iso.hom_inv_id_app _ _) S Pp rfl
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  | succ d ih =>
    have : SmoothOfRelativeDimension d
        ((relativePolynomialModel K A d).j ≫ (relativePolynomialModel K A d).p) :=
      (relativePolynomialModel K A d).fac.symm ▸
        WeilConjectures.PoincareDuality.TraceFK.relativePolynomial_smooth A d
    have : SmoothOfRelativeDimension d
        ((relativePolynomialModel K A' d).j ≫ (relativePolynomialModel K A' d).p) :=
      (relativePolynomialModel K A' d).fac.symm ▸
        WeilConjectures.PoincareDuality.TraceFK.relativePolynomial_smooth A' d
    rw [ast_succ ℓ hℓ A d C hC, ast_succ ℓ hℓ A' d C' hC']
    obtain ⟨vQ, hK, hQ⟩ := WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange K φ d
    obtain ⟨g', hI, hR⟩ := P1_baseChange_isPullback (MvPolynomial.map (σ := Fin d) φ.toRingHom)
    have hE := relativePolynomialSuccIso_isPullback φ.toRingHom d
    have S := higherShriekConstSourceIso_baseChange ℓ (relativePolynomialSuccIso A d)
      (relativePolynomialSuccIso A' d) C.j C'.j C.p C'.p hE hJ hP (2 * (d + 1)) ν
    have St := relativeAffineTopStep_baseChange ℓ hℓ (φB φ d)
      ((relativePolynomialSuccIso A d).hom ≫ C.j) C.p
      (relativePolynomialModel K A d).j (relativePolynomialModel K A d).p hC
      (relativePolynomialModel_locallyProjective K A d) (hs K A d C)
      ((relativePolynomialSuccIso A' d).hom ≫ C'.j) C'.p
      (relativePolynomialModel K A' d).j (relativePolynomialModel K A' d).p hC'
      (relativePolynomialModel_locallyProjective K A' d) (hs K A' d C') d
      (hE.paste_vert hJ) hP hK hQ hI hR ν
    have IH := ih (relativePolynomialModel K A d) (relativePolynomialModel_locallyProjective K A d)
      (relativePolynomialModel K A' d) (relativePolynomialModel_locallyProjective K A' d) hK hQ
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
      Category.assoc]
    refine succ_abstract ?_ (Iso.hom_inv_id_app _ _) S St rfl IH
    rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]

end WeilConjectures.Etale
end

end
