-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_reduction_forget_support
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:53.397156+00:00
-- url     : https://prove2.me/submissions/0ff10cad-d484-4478-bd1c-0fd065fac277

import Mathlib
import Theorems.hex_a3.hex_36.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_forgetSupport_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_reduction_forget_support`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

section
variable {U P U' P' : Scheme.{0}}
  (j : U ⟶ P)
  [IsOpenImmersion j]
  (j' : U' ⟶ P')
  [IsOpenImmersion j']
  (n : ℕ)

end

/-- Forgetting supports commutes with restriction to the reduction -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction (reducedOpenMap j) n)]
    (z : HcTwo j n) :
    pullbackCoeff (reductionInclusion P) (betaMu (reductionInclusion P) n) 2
        (forgetSupport j n z) =
      forgetSupport (reducedOpenMap j) n (reductionRestriction j n z) :=
  q2_forgetSupport_pullback j (reductionInclusion P) (reducedSourceMap j)
    (reducedOpenMap j) (IsPullback.of_hasPullback j (reductionInclusion P)) p n hn z

end WeilConjectures.CurveTrace.Nonreduced
end

end
