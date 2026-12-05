-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:18.043511+00:00
-- url     : https://prove2.me/submissions/4b0cc8dc-618c-47dc-afb7-70e43bcc7bc5

import Mathlib
import Theorems.hex_95.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_openFiniteConstTrace_eq
import Theorems.hex_07.hex_c9.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_app
import Theorems.hex_56.hex_4b.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTrace_openFiniteModel_app
import Theorems.hex_8e.hex_3b.Thm_WeilConjectures_PoincareDuality_TraceFK_zero_readback_of_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfTraceConst_openFiniteModel_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The derived constant trace of a finite model in degree zero is the ordinary trace -/
theorem _root_.solution {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (A : Ab.{1}) :
    (qfTraceConst (openFiniteModel j p)).app A =
      (higherDirectImageZeroIso p).hom.app ((shriek j).obj (const U A)) ≫
        openFiniteConstTrace j p A :=
  zero_readback_of_eq (higherDirectImage p 0) (smallEtalePushforward p) (higherDirectImageZeroIso p).hom
    ((shriek j).map (constIso (j ≫ p) A).inv) _ _ _ _
    (qfTraceConst_app (openFiniteModel j p) A) (qfTrace_openFiniteModel_app j p (const Y A))
    (openFiniteConstTrace_eq j p A)

end WeilConjectures.PoincareDuality.TraceFK
end

end
