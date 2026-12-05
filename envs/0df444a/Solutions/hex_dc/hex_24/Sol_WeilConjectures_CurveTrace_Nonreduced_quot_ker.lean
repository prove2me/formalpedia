-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.quot_ker
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:40.196119+00:00
-- url     : https://prove2.me/submissions/00c46c65-0b0d-4e1e-81b2-3a3780691c26

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.quot_ker`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The ideal of a closed immersion identified with $\operatorname{Spec}R/I$ is $I$ -/
theorem _root_.solution {R : Type u} [CommRing R] {X' : Scheme.{u}} (I : Ideal R)
    (ε : X' ≅ Spec (CommRingCat.of (R ⧸ I))) :
    RingHom.ker (((ε.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) = I := by
  ext r
  rw [RingHom.mem_ker, RingHom.comp_apply]
  have hnat := congrArg (fun φ => φ.hom r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hnat
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, ← hnat]
  have hinj : Function.Injective (ε.hom.appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv.hom) := by
    have hid : ε.hom.appTop ≫ ε.inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, ε.inv_hom_id]
      rfl
    have h1 : Function.Injective ε.hom.appTop.hom :=
      Function.LeftInverse.injective (g := ε.inv.appTop.hom) fun x => by
        have hx := congrArg (fun φ => φ.hom x) hid
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] using hx
    have h2 : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv
    exact h1.comp h2.1
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h0
    exact hinj (by rw [RingHom.comp_apply, h0, map_zero])
  · intro h0
    rw [h0, map_zero, map_zero]

end WeilConjectures.CurveTrace.Nonreduced

end
