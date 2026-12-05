-- Prove2me | solution 1 for WeilConjectures.Etale.conjugateEquiv_shriekIdIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:55.557161+00:00
-- url     : https://prove2.me/submissions/f5dc327c-54e0-416e-af7d-efe402e91f67

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Theorems.hex_a3.hex_2d.Thm_WeilConjectures_Etale_conjugateEquiv_ofNatIsoRight_left

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.conjugateEquiv_shriekIdIso_hom`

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

/-- The identification $1_!\cong\mathrm{id}$ is conjugate to $1^*\cong\mathrm{id}$ -/
theorem _root_.solution (X : Scheme.{0}) :
    conjugateEquiv Adjunction.id (shriekAdj (𝟙 X)) (shriekIdIso X).hom = (restrIdIso X).inv := by
  have h := conjugateEquiv_ofNatIsoRight_left Adjunction.id (restrIdIso X).symm (shriekAdj (𝟙 X))
    (shriekIdIso X).hom
  rw [shriekIdIso, conjugateEquiv_leftAdjointUniq_hom] at h
  rw [shriekIdIso]
  exact (Iso.hom_comp_eq_id (restrIdIso X)).mp (by simpa using h.symm)

end WeilConjectures.Etale
end

end
