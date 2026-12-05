-- Prove2me | solution 1 for WeilConjectures.Etale.higherCompactificationBaseChange_isIso_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:30.366607+00:00
-- url     : https://prove2.me/submissions/671d0ee4-d863-4aaa-871d-ba717de3cddc

import Mathlib
import Definitions.hex_d8.hex_9a.Def_WeilConjectures_Etale_HigherCompactificationBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherCompactificationBaseChange_isIso_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- The compactly supported base change map is the base change map of a direct image -/
theorem _root_.solution
    {U P S Pprime Sprime : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (g : Sprime ⟶ S) (gprime : Pprime ⟶ P) (pprime : Pprime ⟶ Sprime)
    (h : IsPullback gprime pprime p g) (q : ℕ)
    (F : SmallEtaleAbelianSheaf U) :
    IsIso (WeilConjectures.Etale.higherCompactificationBaseChange
      j p g gprime pprime h q F) ↔
      IsIso (higherDirectImageBaseChange h q ((shriek j).obj F)) := by
  rfl
end

end
