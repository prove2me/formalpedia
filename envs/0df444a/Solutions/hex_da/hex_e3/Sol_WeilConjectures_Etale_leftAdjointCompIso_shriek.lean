-- Prove2me | solution 1 for WeilConjectures.Etale.leftAdjointCompIso_shriek
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:07.912218+00:00
-- url     : https://prove2.me/submissions/05167678-d493-40ce-830a-30235e8ee345

import Mathlib
import Theorems.hex_84.hex_1d.Thm_WeilConjectures_Etale_shriekCompIso_eq_leftAdjointCompIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.leftAdjointCompIso_shriek`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

universe u

/-- The composition isomorphism of extensions by zero is the one of left adjoints -/
theorem _root_.solution {U V Z : Scheme.{u}} (j : U ⟶ V) (k : V ⟶ Z) [Etale j] [Etale k] :
    Adjunction.leftAdjointCompIso (shriekAdj j) (shriekAdj k) (shriekAdj (j ≫ k)) (restrCompIso j k).symm =
      (shriekCompIso j k).symm := by
  rw [shriekCompIso_eq_leftAdjointCompIso, Iso.symm_symm_eq]

end WeilConjectures.Etale
end

end
