-- Prove2me | solution 1 for WeilConjectures.Etale.preimage_preimage_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:27.265837+00:00
-- url     : https://prove2.me/submissions/a0e451fc-3cf5-4cdb-aa41-e38af3e050ae

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.preimage_preimage_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.Etale

/-- Preimages along equal composites -/
theorem _root_.solution {X Y Y' Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y')
    (g' : Y' ⟶ Z) (h : f ≫ g = f' ≫ g') (W : Z.Opens) : f ⁻¹ᵁ g ⁻¹ᵁ W = f' ⁻¹ᵁ g' ⁻¹ᵁ W := by
  rw [← Scheme.Hom.comp_preimage, h, Scheme.Hom.comp_preimage]

end WeilConjectures.Etale
end

end
