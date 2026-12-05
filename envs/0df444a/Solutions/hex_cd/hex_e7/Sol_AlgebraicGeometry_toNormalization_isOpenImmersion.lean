-- Prove2me | solution 1 for AlgebraicGeometry.toNormalization_isOpenImmersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:49.649508+00:00
-- url     : https://prove2.me/submissions/dd8432ee-9a62-4ccc-bd54-8ef9d72fa97f

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.toNormalization_isOpenImmersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- A quasi-finite separated morphism is open in its normalization -/
theorem _root_.solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] :
    IsOpenImmersion f.toNormalization := by
  exact inferInstance

end
