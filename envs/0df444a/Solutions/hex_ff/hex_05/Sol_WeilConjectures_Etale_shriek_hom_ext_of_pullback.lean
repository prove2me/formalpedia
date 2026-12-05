-- Prove2me | solution 1 for WeilConjectures.Etale.shriek_hom_ext_of_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:43.142209+00:00
-- url     : https://prove2.me/submissions/a728c2a2-24d7-4948-a187-4adf3d99de30

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriek_hom_ext_of_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Maps out of an extension by zero are determined by their restriction -/
theorem _root_.solution {U X : Scheme.{0}} (σ : U ⟶ X) [IsOpenImmersion σ]
    {M : SmallEtaleAbelianSheaf U} {N : SmallEtaleAbelianSheaf X} (f g : (shriek σ).obj M ⟶ N)
    (h : (smallEtalePullback σ).map f = (smallEtalePullback σ).map g) : f = g := by
  apply ((shriekAdj σ).homEquiv M N).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  congr 1
  rw [← cancel_mono ((restrIsoPullback σ).hom.app N), (restrIsoPullback σ).hom.naturality,
    (restrIsoPullback σ).hom.naturality, h]

end WeilConjectures.Etale
end

end
