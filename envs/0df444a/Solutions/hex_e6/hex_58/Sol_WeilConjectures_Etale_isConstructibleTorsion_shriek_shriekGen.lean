-- Prove2me | solution 1 for WeilConjectures.Etale.isConstructibleTorsion_shriek_shriekGen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:01.213099+00:00
-- url     : https://prove2.me/submissions/718f0840-11fc-4306-a445-f6b4aeb252ba

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen
import Theorems.hex_58.hex_5c.Thm_WeilConjectures_PoincareDuality_isConstructibleTorsion_shriekGen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isConstructibleTorsion_shriek_shriekGen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

open WeilConjectures WeilConjectures.Etale in

/-- $e_!j_!\Lambda$ is constructible -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {X W V : Scheme.{0}} (e : W ⟶ X) [Etale e] [IsSeparated e] [QuasiCompact e]
    (j : V ⟶ W) [Etale j] [IsSeparated j] [QuasiCompact j] [IsLocallyNoetherian X] (ν : ℕ) :
    IsConstructibleTorsion
      ((WeilConjectures.Etale.shriek e).obj (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) := by

  have i : (WeilConjectures.Etale.shriek e).obj (WeilConjectures.PoincareDuality.shriekGen ℓ j ν) ≅
      WeilConjectures.PoincareDuality.shriekGen ℓ (j ≫ e) ν :=
    (WeilConjectures.Etale.shriek e).mapIso (WeilConjectures.PoincareDuality.shriekGenIso ℓ j ν) ≪≫
      ((WeilConjectures.Etale.shriekCompIso j e).app
        (WeilConjectures.Etale.const V (WeilConjectures.Etale.Lam.{0} ℓ ν))).symm ≪≫
      (WeilConjectures.PoincareDuality.shriekGenIso ℓ (j ≫ e) ν).symm
  exact (isConstructibleTorsion_iso i).2
    (WeilConjectures.PoincareDuality.isConstructibleTorsion_shriekGen ℓ (j ≫ e) ν)
end

end
