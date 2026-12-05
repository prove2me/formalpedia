-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.good_Ysh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:45:48.957142+00:00
-- url     : https://prove2.me/submissions/731a7bcd-4116-4c2e-9ea3-f0587f32fd89

import Mathlib
import Definitions.hex_50.hex_54.Def_WeilConjectures_TraceFormula_ProjStalk
import Definitions.hex_3d.hex_d9.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.good_Ysh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) (N : ℕ)
  (j : Y ⟶ PS A N) [IsClosedImmersion j] (hj : j ≫ ProjSpace.π A N = f)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

include K hj in

/-- Restriction to the closed fibre over a strict henselization -/
theorem _root_.solution : Good (gκ f s) := by
  have := isPullback_Ysh_PS f N j hj s
  have : IsClosedImmersion ((isPullback_PS_tc s N).lift (pullback.fst f (tc s) ≫ j)
      (pullback.snd f (tc s)) (by rw [Category.assoc, hj, pullback.condition])) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_Ysh_PS f N j hj s)
      inferInstance
  exact good_closed_PS K s N _ (isPullback_Yκ f N j hj s)

end WeilConjectures.TraceFormula.Proj
end

end
