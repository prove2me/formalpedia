-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:12.45188+00:00
-- url     : https://prove2.me/submissions/8738ddee-cff1-4c0d-90c7-a7222238c4b3

import Mathlib
import Theorems.hex_49.hex_37.Thm_WeilConjectures_PoincareDuality_AcycLocal_tHens_baseChange_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale

section THens

variable (A : Type) [CommRing A] (I : Ideal A)

/-- Henselization along (I, X) commutes with finite base change -/
theorem _root_.solution (A' : Type) [CommRing A'] [Algebra A A'] [Module.Finite A A'] :
    letI := (tBase A I).toAlgebra
    Nonempty (THens A I ⊗[A] A' ≃+* THens A' (I.map (algebraMap A A'))) :=
  let ⟨e, _⟩ := tHens_baseChange_spec A I A'
  ⟨e⟩

end THens

end WeilConjectures.PoincareDuality.AcycLocal
end

end
