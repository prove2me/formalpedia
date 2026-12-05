-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.flat_of_isField_stalk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:38.225227+00:00
-- url     : https://prove2.me/submissions/d3c5e8ac-cef1-4b20-86f2-20b0532f9582

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.flat_of_isField_stalk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem flat_of_isField {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hA : IsField A) :
    φ.Flat := by
  letI := φ.toAlgebra
  letI : Field A := hA.toField
  show Module.Flat A B
  haveI : Module.Free A B := Module.Free.of_divisionRing A B
  exact Module.Flat.of_free

/-- A morphism landing in points with field local rings is flat -/
theorem _root_.solution {S Y : Scheme.{u}} (f : S ⟶ Y)
    (h : ∀ s : S, IsField (Y.presheaf.stalk (f s))) : Flat f :=
  Flat.of_stalkMap f fun s => flat_of_isField _ (h s)

end WeilConjectures.CurveTrace.Nonreduced

end
