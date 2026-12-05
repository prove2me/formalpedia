-- Prove2me | solution 1 for WeilConjectures.Etale.finite_h0_constant_zmod
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:32.728909+00:00
-- url     : https://prove2.me/submissions/8e5d916a-70bc-4372-b007-42bb530cd3f1

import Mathlib
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_h0_constant_zmod`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- $H^0(X,\mathbb Z/n)$ is finite for connected $X$ -/
theorem _root_.solution
    (X : Scheme.{0}) [hconnected : ConnectedSpace X]
    (n : ℕ) [hn : NeZero n] :
    Finite ((constZN X n).H 0) := by
  have e := WeilConjectures.Etale.LocConstU.H0Equiv X (ZN.{0} n)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hfinite : Finite (LocallyConstant X (ZN.{0} n)) := by
    refine Finite.of_injective (fun f ↦ f x₀) fun f g h ↦ LocallyConstant.ext fun x ↦ ?_
    rw [f.apply_eq_of_preconnectedSpace x x₀, g.apply_eq_of_preconnectedSpace x x₀]
    exact h
  exact e.toEquiv.finite_iff.2 hfinite

end WeilConjectures.Etale
end

end
