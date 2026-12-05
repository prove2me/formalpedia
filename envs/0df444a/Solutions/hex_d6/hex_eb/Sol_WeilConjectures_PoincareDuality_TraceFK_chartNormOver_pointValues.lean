-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormOver_pointValues
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:22.485397+00:00
-- url     : https://prove2.me/submissions/e62dd060-bffd-4aa8-b225-749b85e16c64

import Mathlib
import Definitions.hex_16.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAffine
import Definitions.hex_73.hex_62.Def_WeilConjectures_Etale_TraceFlatChangeHeavy
import Theorems.hex_12.hex_9f.Thm_WeilConjectures_PoincareDuality_TraceFK_chartAffineNorm_pointValues

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormOver_pointValues`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
/-- The norm over an étale object at a point -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [IsLocallyNoetherian Y] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (V : Y.Etale) [IsAffine V.left]
    (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : Γ(((smallEtaleBaseChange f).obj V).left, ⊤)) :
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    chartPointRingEval x.left (chartNormOver f V a) =
      ∏ t : FibPt f s, chartPointRingEval (liftPt f s t x).left a ^ fibreWeight f s t := by
  have aux (q : Spec (.of K) ⟶ V.left) (s' : Spec (.of K) ⟶ Y)
      (hqs : q ≫ V.hom = s') (x' : (Scheme.pointSmallEtale s').fiber.obj V)
      (hx : x'.left = q) :
      let : Finite (FibPt f s') := fibPt_finite
      let : Fintype (FibPt f s') := Fintype.ofFinite _
      chartPointRingEval q (chartNormOver f V a) =
        ∏ t : FibPt f s', chartPointRingEval (liftPt f s' t x').left a ^ fibreWeight f s' t := by
    subst s'
    let x : (Scheme.pointSmallEtale (q ≫ V.hom)).fiber.obj V := Over.homMk q rfl
    have hxx : x' = x := Over.OverMorphism.ext hx
    rw [hxx]
    let p : pullback V.hom f ⟶ V.left := pullback.fst V.hom f
    have hp : IsFinite p :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite)
        (IsPullback.of_hasPullback V.hom f).flip ‹IsFinite f›
    have hflat : Flat p :=
      Flat.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback V.hom f).flip ‹Flat f›
    have : IsAffine (pullback V.hom f) := isAffine_of_isAffineHom p
    have : Etale V.hom := V.prop
    have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (Y := Y) V.hom
    let : Finite (FibPt p q) := fibPt_finite
    let : Fintype (FibPt p q) := Fintype.ofFinite _
    let s := q ≫ V.hom
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    let h := (IsPullback.of_hasPullback V.hom f).flip
    let e := fibPtEquiv h q
    have H : chartPointRingEval q (chartNormOver f V a) =
        ∏ t : FibPt p q, chartPointRingEval t.val a ^ fibreWeight p q t :=
      chartAffineNorm_pointValues p q a
    refine H.trans (Fintype.prod_equiv e _ _ ?_)
    intro t
    have ht : (liftPt f s (e t) x).left = t.val := by
      change fibLift f s q rfl (e t) = t.val
      apply pullback.hom_ext
      · exact (fibLift_fst f s q rfl (e t)).trans t.property.symm
      · exact fibLift_snd f s q rfl (e t)
    rw [ht]
    exact congrArg (fun w ↦ chartPointRingEval t.val a ^ w)
      (fibreWeight_baseChange f p q h t)
  exact aux x.left s (Over.w x) x rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end
