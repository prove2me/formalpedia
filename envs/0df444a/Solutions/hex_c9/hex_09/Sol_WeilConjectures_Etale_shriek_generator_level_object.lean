-- Prove2me | solution 1 for WeilConjectures.Etale.shriek_generator_level_object
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:16:04.774932+00:00
-- url     : https://prove2.me/submissions/9ba3a649-63de-4c2e-8847-3eb4dd5d398b

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriek_generator_level_object`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
universe u v
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.CoefficientComplex
open WeilConjectures.CurveTrace.CoefficientComplex.Coefficients

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- The terms of the generator diagram -/
theorem _root_.solution
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {U V : Scheme.{0}}
    (j : V ⟶ U) [hj : Etale j] (ν : ℕ) :
    (CurveTr.Dsh ℓ U ⋙ restr j ⋙ shriekSh j ⋙
      DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj ν =
      (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj
        (shriekGen ℓ j ν) := by
  rfl

end WeilConjectures.Etale
end

end
