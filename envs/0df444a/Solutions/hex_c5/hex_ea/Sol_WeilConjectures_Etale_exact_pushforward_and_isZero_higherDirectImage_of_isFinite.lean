-- Prove2me | solution 1 for WeilConjectures.Etale.exact_pushforward_and_isZero_higherDirectImage_of_isFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:46.316157+00:00
-- url     : https://prove2.me/submissions/e32d62cb-bde6-4b5a-8d43-87b60ef6f755

import Mathlib
import Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Theorems.hex_84.hex_88.Thm_WeilConjectures_P1Proper_N18_isZero_higherDirectImage_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exact_pushforward_and_isZero_higherDirectImage_of_isFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

open WeilConjectures WeilConjectures.Etale in

/-- Finite direct images are exact -/
theorem _root_.solution
    {X Y : Scheme.{u}} (π : Y ⟶ X) [IsFinite π] :
    (smallEtalePushforward π).PreservesHomology ∧
      ∀ (G : SmallEtaleAbelianSheaf Y) (n : ℕ),
        IsZero ((WeilConjectures.Etale.higherDirectImage π (n + 1)).obj G) := by
  exact ⟨WeilConjectures.Etale.pushforward_preservesHomology_finite π,
    WeilConjectures.P1Proper.N18.isZero_higherDirectImage_finite π⟩
end

end
