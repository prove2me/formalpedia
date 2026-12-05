-- Prove2me | solution 1 for AlgebraicGeometry.section_is_closed_immersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:30.488457+00:00
-- url     : https://prove2.me/submissions/51081efc-5f79-4259-bc2c-d0cda4bf6d70

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.section_is_closed_immersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace AlgebraicGeometry

/-- A section of a separated morphism is a closed immersion -/
theorem _root_.solution {X S : Scheme.{u}} (p : X ⟶ S)
    [hp : IsSeparated p] (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    IsClosedImmersion s := by
  letI hcomp : IsClosedImmersion (s ≫ p) := by
    rw [hs]
    infer_instance
  exact IsClosedImmersion.of_comp s p

end AlgebraicGeometry
end

end
