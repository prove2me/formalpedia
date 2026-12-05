-- Prove2me | solution 1 for AlgebraicGeometry.exists_finite_proper_normalization_compactification
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:50.920578+00:00
-- url     : https://prove2.me/submissions/4171f46b-20da-4d25-8e8c-98cb965929a4

import Mathlib
import Theorems.hex_b8.hex_a6.Thm_AlgebraicGeometry_etale_open_composite_geometry
import Theorems.hex_cd.hex_e7.Thm_AlgebraicGeometry_toNormalization_isOpenImmersion
import Theorems.hex_6b.hex_02.Thm_WeilConjectures_PoincareDuality_FundSucc_isFinite_fromNormalization_prime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_finite_proper_normalization_compactification`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory

/-- A finite compactification over a proper base -/
theorem _root_.solution
    {K : Type} [hK : Field K] {W U X : Scheme.{0}}
    (e : W ⟶ U) (j : U ⟶ X) (b : X ⟶ Spec (CommRingCat.of K))
    [he : Etale e] [hj : IsOpenImmersion j]
    [hes : IsSeparated e] [heq : QuasiCompact e] [hjq : QuasiCompact j]
    [hb : IsProper b] [hs : Smooth ((e ≫ j) ≫ b)] :
    ∃ (C : Scheme.{0}) (i : W ⟶ C) (q : C ⟶ X),
      IsOpenImmersion i ∧ IsFinite q ∧ IsProper (q ≫ b) ∧
        i ≫ q = e ≫ j ∧ i ≫ (q ≫ b) = (e ≫ j) ≫ b := by
  let f : W ⟶ X := e ≫ j
  have hgeometry := etale_open_composite_geometry e j (f ≫ b)
  letI hfFiniteType : LocallyOfFiniteType f := hgeometry.2.2.1
  letI hfSeparated : IsSeparated f := hgeometry.2.1
  letI hfCompact : QuasiCompact f := hgeometry.2.2.2.1
  letI hfQuasiFinite : LocallyQuasiFinite f := hgeometry.2.2.2.2.1
  letI hWReduced : IsReduced W := hgeometry.2.2.2.2.2
  have hi : IsOpenImmersion f.toNormalization := toNormalization_isOpenImmersion f
  letI hqFinite : IsFinite f.fromNormalization :=
    WeilConjectures.PoincareDuality.FundSucc.isFinite_fromNormalization_prime K K b f
  have hproper : IsProper (f.fromNormalization ≫ b) := inferInstance
  refine ⟨f.normalization, f.toNormalization, f.fromNormalization,
    hi, hqFinite, hproper, ?_, ?_⟩
  · exact f.toNormalization_fromNormalization
  · rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
end

end
