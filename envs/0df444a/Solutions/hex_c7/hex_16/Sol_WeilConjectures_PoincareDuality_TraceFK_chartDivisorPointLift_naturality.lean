-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartDivisorPointLift_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:07.420784+00:00
-- url     : https://prove2.me/submissions/4733e24a-6921-40e3-a82f-b2ee8d916253

import Mathlib
import Definitions.hex_13.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartDivisorPointLift_naturality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Y)
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in

/-- Naturality of point lifts -/
theorem _root_.solution {W V : Y.Etale} (a : W ⟶ V)
    (y : (etalePt (kPts cY)).obj W)
    (t : FibPt f (y.1 ≫ W.hom))
    (t' : FibPt f (((etalePt (kPts cY)).map a y).1 ≫ V.hom))
    (ht : t.1 = t'.1) :
    (etalePt (kPts cX)).map ((smallEtaleBaseChange f).map a)
        (chartDivisorPointLift f cX cY hf W y t) =
      chartDivisorPointLift f cX cY hf V ((etalePt (kPts cY)).map a y) t' := by
  apply Subtype.ext
  let b := ((smallEtaleBaseChange f).map a).left
  let z := fibLift f _ y.1 rfl t
  let z' := fibLift f _ ((etalePt (kPts cY)).map a y).1 rfl t'
  change z ≫ b = z'
  apply pullback.hom_ext
  · have hb : b ≫ pullback.fst V.hom f = pullback.fst W.hom f ≫ a.left :=
      pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) hb).trans
      ((fibLift_fst_assoc f _ _ _ t a.left).trans (fibLift_fst f _ _ _ t').symm))
  · have hb : b ≫ pullback.snd V.hom f = pullback.snd W.hom f :=
      pullback.lift_snd _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) hb).trans
      ((fibLift_snd f _ _ _ t).trans (ht.trans (fibLift_snd f _ _ _ t').symm)))

end WeilConjectures.PoincareDuality.TraceFK
end

end
