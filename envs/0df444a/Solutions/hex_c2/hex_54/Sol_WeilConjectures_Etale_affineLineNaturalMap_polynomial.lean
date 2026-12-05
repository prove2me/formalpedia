-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineNaturalMap_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:32.376178+00:00
-- url     : https://prove2.me/submissions/0ec6def9-affe-4dbe-b8b7-fabb929ef08b

import Mathlib
import Theorems.hex_7a.hex_35.Thm_WeilConjectures_Etale_affine_line_coefficients_counit
import Theorems.hex_a0.hex_38.Thm_WeilConjectures_Etale_affineLineNaturalMap_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineNaturalMap_polynomial`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι isClosedImmersion_infι)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The natural map of Freitag–Kiehl II 1.9 on the polynomial model -/
theorem _root_.solution (A : Type) [CommRing A] (M : Ab.{1}) :
    letI closedInfinity : IsClosedImmersion (infι A) := isClosedImmersion_infι A
    (higherDirectImage (P1.π A) 2).map ((affineLine_coefficients A).hom.app M ≫
      (shriekAdj (jCompl (infι A))).counit.app (const (P1 A) M)) = affineLineNaturalMap A M := by
  rw [affine_line_coefficients_counit A M]
  exact (affineLineNaturalMap_eq A M).symm

end WeilConjectures.Etale
end

end
