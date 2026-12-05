-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormDivisor_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:24.891173+00:00
-- url     : https://prove2.me/submissions/67c134a7-a04d-4e65-bf75-4bf2d4828d2e

import Mathlib
import Definitions.hex_69.hex_19.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGeneric
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormDivisor_of_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in
private def chartDivisorSum (V : Y.Etale)
    (φ : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → ℤ)
    (y : (etalePt (kPts cY)).obj V) : ℤ := by
  let : Finite (FibPt f (y.1 ≫ V.hom)) := fibPt_finite
  exact ∑ᶠ t : FibPt f (y.1 ≫ V.hom), φ (chartDivisorPointLift f cX cY hf V y t)

include hf in
private theorem chartDivisorSum_naturality {V W : Y.Etale} (a : W ⟶ V)
    (φ : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → ℤ)
    (y : (etalePt (kPts cY)).obj W) :
    chartDivisorSum f cX cY hf V φ ((etalePt (kPts cY)).map a y) =
      chartDivisorSum f cX cY hf W (φ ∘ (etalePt (kPts cX)).map ((smallEtaleBaseChange f).map a)) y := by
  let z := (etalePt (kPts cY)).map a y
  have h : z.1 ≫ V.hom = y.1 ≫ W.hom :=
    (Category.assoc _ _ _).trans (congrArg (y.1 ≫ ·) (MorphismProperty.Over.w a))
  let : Finite (FibPt f (z.1 ≫ V.hom)) := fibPt_finite
  let : Finite (FibPt f (y.1 ≫ W.hom)) := fibPt_finite
  let : Fintype (FibPt f (z.1 ≫ V.hom)) := Fintype.ofFinite _
  let : Fintype (FibPt f (y.1 ≫ W.hom)) := Fintype.ofFinite _
  let e : FibPt f (z.1 ≫ V.hom) ≃ FibPt f (y.1 ≫ W.hom) :=
    { toFun := fun t ↦ ⟨t.1, t.2.trans h⟩
      invFun := fun t ↦ ⟨t.1, t.2.trans h.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp only [chartDivisorSum, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e _ _ (fun t ↦
    congrArg φ (chartDivisorPointLift_naturality f cX cY hf a y (e t) t rfl).symm)

variable [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

omit [IsIntegral Y] [SmoothOfRelativeDimension 1 cY] in
include hf in
private theorem chartDivisorSum_mem (V : Y.Etale)
    (z : ToType ((Dq cX).obj.obj (op ((smallEtaleBaseChange f).obj V)))) :
    chartDivisorSum f cX cY hf V (Cech.val z) ∈ Cech.Dsub (etalePt (kPts cY)) (qcObj Y) V := by
  classical
  intro W a hW
  let W' := (smallEtaleBaseChange f).obj W
  let b := (smallEtaleBaseChange f).map a
  let p : W'.left ⟶ W.left := pullback.fst W.hom f
  have : CompactSpace W.left := hW
  have : IsFinite p := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (IsPullback.of_hasPullback W.hom f).flip ‹IsFinite f›
  have hW' : W' ∈ qcObj X := QuasiCompact.compactSpace_of_compactSpace p
  let ψ := Cech.val z ∘ (etalePt (kPts cX)).map b
  have hψ : (Function.support ψ).Finite := z.down.2 W' b hW'
  refine (hψ.image (chartDivisorPointMap f cX cY hf W)).subset ?_
  intro y hy
  change chartDivisorSum f cX cY hf V (Cech.val z) ((etalePt (kPts cY)).map a y) ≠ 0 at hy
  rw [chartDivisorSum_naturality] at hy
  by_contra hn
  apply hy
  let : Finite (FibPt f (y.1 ≫ W.hom)) := fibPt_finite
  let : Fintype (FibPt f (y.1 ≫ W.hom)) := Fintype.ofFinite _
  rw [chartDivisorSum, finsum_eq_sum_of_fintype]
  apply Finset.sum_eq_zero
  intro t _
  by_contra ht
  exact hn ⟨chartDivisorPointLift f cX cY hf W y t, ht,
    chartDivisorPointLift_map f cX cY hf W y t⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
  [IsFinite (Spec.map (chartFunctionFieldMap f))] [Flat (Spec.map (chartFunctionFieldMap f))]

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- Norms and divisors commute, checked on sections -/
theorem _root_.solution
    (h : ∀ (d : ChartData Y)
      (s : ToType (((smallEtalePushforward f).obj (Gpush X)).obj.obj (op d.obj)))
      (y : (etalePt (kPts cY)).obj d.obj),
      Cech.val ((chartDivisorPush f cX cY hf).hom.app (op d.obj)
        ((divMap cX).hom.app (op ((smallEtaleBaseChange f).obj d.obj)) s)) y =
      Cech.val ((divMap cY).hom.app (op d.obj) ((chartNormGeneric f).hom.app (op d.obj) s)) y) :
    (smallEtalePushforward f).map (divMap cX) ≫ chartDivisorPush f cX cY hf =
      chartNormGeneric f ≫ divMap cY := by
  letI := chartIncl_isCoverDense cY
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := chartIncl Y) (ℱ' := Dq cY)).symm.injective
  apply NatTrans.ext
  funext d
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  apply Cech.val_injective
  funext y
  change Cech.val
      (((smallEtalePushforward f).map (divMap cX) ≫ chartDivisorPush f cX cY hf).hom.app
        (op d.unop.obj) s) y =
    Cech.val ((chartNormGeneric f ≫ divMap cY).hom.app (op d.unop.obj) s) y
  rw [sheafHom_comp_app, sheafHom_comp_app, smallEtalePushforward_map_app]
  exact h d.unop s y

variable [Flat f] [IsLocallyNoetherian Y]

end WeilConjectures.PoincareDuality.TraceFK
end

end
