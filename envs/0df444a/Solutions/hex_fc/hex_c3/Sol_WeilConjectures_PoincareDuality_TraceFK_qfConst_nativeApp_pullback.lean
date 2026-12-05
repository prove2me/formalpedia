-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:35.788105+00:00
-- url     : https://prove2.me/submissions/5059da44-f99e-4ef7-8b76-200275d7fd38

import Mathlib
import Theorems.hex_68.hex_91.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_nativeApp_ordinary

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_nativeApp_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- Pulled-back reading of the constant trace of a finite model -/
theorem _root_.solution
    {U P Y T : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : T ⟶ Y) (A : Ab.{1}) :
    (smallEtalePullback v).map ((qfTraceConst (openFiniteModel j p)).app A) =
      (smallEtalePullback v).map
        ((higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
          (qfTrace (openFiniteModel j p)).app (const Y A)) := by
  exact congrArg (fun f ↦ (smallEtalePullback v).map f)
    (qfConst_nativeApp_ordinary j p A)

end WeilConjectures.PoincareDuality.TraceFK
end

end
