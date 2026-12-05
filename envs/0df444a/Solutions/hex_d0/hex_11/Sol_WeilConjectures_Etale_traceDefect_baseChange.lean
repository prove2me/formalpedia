-- Prove2me | solution 1 for WeilConjectures.Etale.traceDefect_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:48.569091+00:00
-- url     : https://prove2.me/submissions/0f7323a7-dfa7-4317-b1c0-0850437a9145

import Mathlib
import Definitions.hex_20.hex_aa.Def_WeilConjectures_Etale_ModelPrecompHeavy
import Theorems.hex_7a.hex_de.Thm_WeilConjectures_Etale_higherShriekConstSourceIso_baseChange
import Theorems.hex_c4.hex_79.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.traceDefect_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineSpaceTop Model higherShriekConstSourceIso)
open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)

namespace WeilConjectures.Etale.BC9c2

private theorem defect_abstract {𝒞 : Type*} [Category* 𝒞] {E Λ H Λ' E' H' : 𝒞}
    (a : E ≅ Λ) (t : E ⟶ H) (b : H ⟶ Λ) (c : Λ ⟶ Λ') (Le : E ⟶ E') (L : H ⟶ H')
    (r' : E' ≅ Λ') (t' : E' ⟶ H') (b' : H' ⟶ Λ')
    (h1 : a.hom ≫ c = Le ≫ r'.hom) (h2 : b ≫ c = L ≫ b') (h3 : t ≫ L = Le ≫ t') :
    (a.inv ≫ t ≫ b) ≫ c = c ≫ r'.inv ≫ t' ≫ b' := by
  have h4 : a.inv ≫ Le = c ≫ r'.inv := by
    rw [← cancel_mono r'.hom, Category.assoc, ← h1, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, h2, reassoc_of% h3, reassoc_of% h4]

end WeilConjectures.Etale.BC9c2

namespace WeilConjectures.Etale

open BC9c2

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace defect commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →ₐ[K] A') (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A')))))
    (hC' : LocallyProjective K C'.p) {vP : C'.P ⟶ C.P}
    (hJ : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) C'.j C.j vP)
    (hP : IsPullback vP C'.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (e : Spec (.of (MvPolynomial (Fin d) A)) ≅ Spec (.of (MvPolynomial (Fin d) A)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))
    (e' : Spec (.of (MvPolynomial (Fin d) A')) ≅ Spec (.of (MvPolynomial (Fin d) A')))
    (he' : e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A'))) =
      Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A'))))
    (hE : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) e'.hom e.hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((traceDefect ℓ hℓ A d C hC e he).app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom ≫
        (traceDefect ℓ hℓ A' d C' hC' e' he').app ν := by
  have h1 := fun ν ↦ relativeAffineSpaceTop_baseChange ℓ hℓ φ d (modelPrecomp C e he) hC
    (modelPrecomp C' e' he') hC' (hE.paste_vert hJ) hP ν
  have h2 := fun ν ↦ relativeAffineSpaceTop_baseChange ℓ hℓ φ d C hC C' hC' hJ hP ν
  have h3 := fun ν ↦ higherShriekConstSourceIso_baseChange ℓ e e' C.j C'.j C.p C'.p hE hJ hP (2 * d) ν

  have h1N : Functor.whiskerRight (relativeAffineSpaceTop ℓ hℓ A d (modelPrecomp C e he) hC).hom
        (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))) ≫ ((Functor.associator (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1})
          (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ)
          (smallEtalePullbackConstantIso (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom) =
      ((Functor.associator (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin d) A)))) (RfShriek.higher (modelPrecomp C e he).j (modelPrecomp C e he).p (2 * d)) (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫
        higherShriekBaseChangeLevels ℓ (modelPrecomp C e he).j (modelPrecomp C e he).p
          (modelPrecomp C' e' he').j (modelPrecomp C' e' he').p (hE.paste_vert hJ) hP (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ A' d (modelPrecomp C' e' he') hC').hom :=
    NatTrans.ext (funext fun ν ↦ by simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp]; exact h1 ν)
  have h2N : Functor.whiskerRight (relativeAffineSpaceTop ℓ hℓ A d C hC).hom (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))) ≫ ((Functor.associator (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1})
          (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ)
          (smallEtalePullbackConstantIso (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom) =
      ((Functor.associator (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin d) A)))) (RfShriek.higher C.j C.p (2 * d)) (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫ higherShriekBaseChangeLevels ℓ C.j C.p C'.j C'.p hJ hP (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ A' d C' hC').hom :=
    NatTrans.ext (funext fun ν ↦ by simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp]; exact h2 ν)
  have h3N : Functor.whiskerRight (higherShriekConstSourceIso ℓ e C.j C.p (2 * d)).hom (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))) ≫
        ((Functor.associator (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin d) A)))) (RfShriek.higher C.j C.p (2 * d)) (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫ higherShriekBaseChangeLevels ℓ C.j C.p C'.j C'.p hJ hP (2 * d)) =
      ((Functor.associator (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin d) A)))) (RfShriek.higher (e.hom ≫ C.j) C.p (2 * d)) (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫
        higherShriekBaseChangeLevels ℓ (e.hom ≫ C.j) C.p (e'.hom ≫ C'.j) C'.p (hE.paste_vert hJ) hP
          (2 * d)) ≫ (higherShriekConstSourceIso ℓ e' C'.j C'.p (2 * d)).hom :=
    NatTrans.ext (funext fun ν ↦ by simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp]; exact h3 ν)

  have hN := defect_abstract
    (Functor.isoWhiskerRight (relativeAffineSpaceTop ℓ hℓ A d (modelPrecomp C e he) hC) (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))))
    _ _ _ _ _ (relativeAffineSpaceTop ℓ hℓ A' d (modelPrecomp C' e' he') hC') _ _ h1N h2N h3N

  have hD : Functor.whiskerRight (traceDefect ℓ hℓ A d C hC e he) (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))) ≫ ((Functor.associator (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1})
          (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ)
          (smallEtalePullbackConstantIso (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom) =
      ((Functor.associator (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology (Spec (.of A))) Ab.{1})
          (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))).hom ≫
        Functor.whiskerLeft (CurveTr.Lseq ℓ)
          (smallEtalePullbackConstantIso (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom) ≫ traceDefect ℓ hℓ A' d C' hC' e' he' := by
    unfold traceDefect
    rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp]
    exact hN

  have hν := congrArg (fun α ↦ α.app ν) hD
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp,
    Functor.whiskerLeft_app] at hν
  exact hν

end WeilConjectures.Etale
end

end
