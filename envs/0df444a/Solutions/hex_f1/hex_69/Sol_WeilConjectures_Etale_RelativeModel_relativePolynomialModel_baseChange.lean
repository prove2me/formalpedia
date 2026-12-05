-- Prove2me | solution 1 for WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:40.926435+00:00
-- url     : https://prove2.me/submissions/573f566f-430a-4750-8398-3083d2f33820

import Mathlib
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RelativeModel.relativePolynomialModel_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.O3BC7m

variable {X S X' S' : Scheme.{0}} {f : X ⟶ S} {f' : X' ⟶ S'} (g : X' ⟶ X) (s : S' ⟶ S)
  (h : IsPullback g f' f s) (c : Model f)

theorem rm_j_fst : (relativeModel g s h c).j ≫ pullback.fst s c.p = f' :=
  pullback.lift_fst _ _ _

theorem rm_j_snd : (relativeModel g s h c).j ≫ pullback.snd s c.p = g ≫ c.j :=
  pullback.lift_snd _ _ _

theorem rm_isPullback_j : IsPullback g (relativeModel g s h c).j c.j (pullback.snd s c.p) := by
  have htotal : IsPullback g ((relativeModel g s h c).j ≫ pullback.fst s c.p) (c.j ≫ c.p) s := by
    rw [rm_j_fst, c.fac]; exact h
  exact htotal.of_bot (rm_j_snd g s h c).symm (IsPullback.of_hasPullback s c.p).flip

end WeilConjectures.Etale.O3BC7m

open WeilConjectures.Etale.O3BC7m in
open WeilConjectures WeilConjectures.Etale in

/-- The intermediate model of relative affine space is compatible with base change -/
theorem _root_.solution (K : Type) [Field K]
    {A A' : Type} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A'] (φ : A →ₐ[K] A')
    (d : ℕ) :
    ∃ i : (relativePolynomialModel K A' d).P ⟶ (relativePolynomialModel K A d).P,
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))
        (relativePolynomialModel K A' d).j (relativePolynomialModel K A d).j i ∧
      IsPullback i (relativePolynomialModel K A' d).p (relativePolynomialModel K A d).p
        (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  let c0 := (polynomialCompactification K d).val
  let sA := Spec.map (CommRingCat.ofHom (algebraMap K A))
  let sA' := Spec.map (CommRingCat.ofHom (algebraMap K A'))
  let gA := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (algebraMap K A)))
  let gA' := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (algebraMap K A')))
  let hA := polynomialBaseChange_isPullback (.of K) (.of A) (CommRingCat.ofHom (algebraMap K A)) d
  let hA' := polynomialBaseChange_isPullback (.of K) (.of A') (CommRingCat.ofHom (algebraMap K A')) d
  have eA : relativePolynomialModel K A d = relativeModel gA sA hA c0 := rfl
  have eA' : relativePolynomialModel K A' d = relativeModel gA' sA' hA' c0 := rfl
  rw [eA, eA']
  let v := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let u := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))
  have hv : v ≫ sA = sA' := by
    simp only [v, sA, sA', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp
  have hu : u ≫ gA = gA' := by
    simp only [u, gA, gA', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x <;> simp
  let i : pullback sA' c0.p ⟶ pullback sA c0.p :=
    pullback.lift (pullback.fst sA' c0.p ≫ v) (pullback.snd sA' c0.p)
      (by rw [Category.assoc, hv, pullback.condition])
  have hi₁ : i ≫ pullback.fst sA c0.p = pullback.fst sA' c0.p ≫ v := pullback.lift_fst _ _ _
  have hi₂ : i ≫ pullback.snd sA c0.p = pullback.snd sA' c0.p := pullback.lift_snd _ _ _
  refine ⟨i, ?_, ?_⟩
  · have s' : IsPullback (u ≫ gA) (relativeModel gA' sA' hA' c0).j c0.j
        (i ≫ pullback.snd sA c0.p) := by
      convert rm_isPullback_j gA' sA' hA' c0 using 1
    have p : u ≫ (relativeModel gA sA hA c0).j = (relativeModel gA' sA' hA' c0).j ≫ i := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hi₁, rm_j_fst, ← Category.assoc, rm_j_fst]
        simp only [u, v, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext x; simp
      · rw [Category.assoc, Category.assoc, hi₂, rm_j_snd, rm_j_snd, ← Category.assoc, hu]
    exact IsPullback.of_right s' p (rm_isPullback_j gA sA hA c0)
  · have s' : IsPullback (i ≫ pullback.snd sA c0.p) (pullback.fst sA' c0.p) c0.p (v ≫ sA) := by
      convert (IsPullback.of_hasPullback sA' c0.p).flip using 1
    exact IsPullback.of_right s' hi₁ (IsPullback.of_hasPullback sA c0.p).flip
end

end
