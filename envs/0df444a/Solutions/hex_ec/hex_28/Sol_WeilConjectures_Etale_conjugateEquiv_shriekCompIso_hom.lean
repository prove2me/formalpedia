-- Prove2me | solution 1 for WeilConjectures.Etale.conjugateEquiv_shriekCompIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:54.413388+00:00
-- url     : https://prove2.me/submissions/3fb812e9-f5be-44a9-9589-30ac4a4c24c1

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Theorems.hex_a3.hex_2d.Thm_WeilConjectures_Etale_conjugateEquiv_ofNatIsoRight_left

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.conjugateEquiv_shriekCompIso_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

private theorem conjugateEquiv_leftAdjointUniq_hom {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G : D ⥤ C} (adj1 : F ⊣ G) (adj2 : F' ⊣ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq adj2).hom = 𝟙 G := by
  simp [Adjunction.leftAdjointUniq]

/-- The composition isomorphism of extensions by zero is conjugate to that of restrictions -/
theorem _root_.solution {X T : Scheme.{0}} (u : X ⟶ T) [Etale u] :
    conjugateEquiv ((shriekAdj (𝟙 X)).comp (shriekAdj u)) (shriekAdj (𝟙 X ≫ u))
      (shriekCompIso (𝟙 X) u).hom = (restrCompIso (𝟙 X) u).inv := by
  have h := conjugateEquiv_ofNatIsoRight_left ((shriekAdj (𝟙 X)).comp (shriekAdj u))
    (restrCompIso (𝟙 X) u).symm (shriekAdj (𝟙 X ≫ u)) (shriekCompIso (𝟙 X) u).hom
  rw [shriekCompIso, conjugateEquiv_leftAdjointUniq_hom] at h
  rw [shriekCompIso]
  exact (Iso.hom_comp_eq_id (restrCompIso (𝟙 X) u)).mp (by simpa using h.symm)

end WeilConjectures.Etale
end

end
