-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartDivisorGlobalPush_degree
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:23.016472+00:00
-- url     : https://prove2.me/submissions/c108cb10-3db5-48e1-895a-316c7cca008a

import Mathlib
import Definitions.hex_e7.hex_06.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegreeHeavy
import Theorems.hex_3b.hex_3a.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorPush_degree

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartDivisorGlobalPush_degree`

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

open private WeilConjectures.PoincareDuality.TraceFK.chartDivisorTerminalIso from Definitions.hex_d5.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartDivisorTerminalIso from Definitions.hex_d5.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree

section Degree

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [CompactSpace X]

private theorem chartDegree_eq_finsum (z : ToType ((Dq c).obj.obj (op (termObj X)))) :
    let : Algebra k X.functionField := ffAlg c
    AlgebraicCurve.Divisor.degree (divisorEquiv c z) =
      ∑ᶠ x : (etalePt (kPts c)).obj (termObj X), Cech.val z x := by
  let : Algebra k X.functionField := ffAlg c
  have : AlgebraicCurve.IsCurveOver k X.functionField := WeilConjectures.isCurveOver_functionField c
  let D := divisorEquiv c z
  let e := placeEquiv c
  have hs : Function.support (D : AlgebraicCurve.Place k X.functionField → ℤ) ⊆ ↑D.support :=
    fun _ hx ↦ Finsupp.mem_support_iff.mpr hx
  have hD : ∀ x, D (e x) = Cech.val z x := by
    intro x
    simp only [D, e, divisorEquiv, AddEquiv.trans_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, globalDivEquiv_apply]
  change AlgebraicCurve.Divisor.degree D = _
  calc
    _ = D.sum (fun _ n ↦ n) := by
      simp only [AlgebraicCurve.Divisor.degree, Finsupp.liftAddHom_apply,
        AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one]
      change D.sum (fun _ n ↦ n * 1) = D.sum (fun _ n ↦ n)
      simp only [mul_one]
    _ = ∑ᶠ v : AlgebraicCurve.Place k X.functionField, D v :=
      (finsum_eq_sum_of_support_subset D hs).symm
    _ = ∑ᶠ x : (etalePt (kPts c)).obj (termObj X), D (e x) :=
      (finsum_comp_equiv e (f := (D : AlgebraicCurve.Place k X.functionField → ℤ))).symm
    _ = _ := congrArg (fun u : ((etalePt (kPts c)).obj (termObj X)) → ℤ ↦ ∑ᶠ x, u x)
      (funext hD)

end Degree

section Push

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- Pushforward of divisors preserves degree -/
theorem _root_.solution [IsProper cX] [IsProper cY]
    (z : ToType ((Dq cX).obj.obj (op (termObj X)))) :
    let : CompactSpace X := compactSpace_of_isProper cX
    let : CompactSpace Y := compactSpace_of_isProper cY
    let : Algebra k X.functionField := ffAlg cX
    let : Algebra k Y.functionField := ffAlg cY
    AlgebraicCurve.Divisor.degree (divisorEquiv cY (chartDivisorGlobalPush f cX cY hf z)) =
      AlgebraicCurve.Divisor.degree (divisorEquiv cX z) := by
  let : CompactSpace X := compactSpace_of_isProper cX
  let : CompactSpace Y := compactSpace_of_isProper cY
  let : Algebra k X.functionField := ffAlg cX
  let : Algebra k Y.functionField := ffAlg cY
  have : CompactSpace (termObj Y).left := inferInstanceAs (CompactSpace Y)
  let e := chartDivisorTerminalIso f
  let P := etalePt (kPts cX)
  let q := (P.mapIso e).toEquiv
  let w := (Dq cX).obj.map e.hom.op z
  have hx := chartDegree_eq_finsum cX z
  have hy := chartDegree_eq_finsum cY (chartDivisorGlobalPush f cX cY hf z)
  refine hy.trans ((chartDivisorPush_degree f cX cY hf (termObj Y) w).trans ?_)
  exact (finsum_comp_equiv q (f := Cech.val z)).trans hx.symm

end Push

end WeilConjectures.PoincareDuality.TraceFK
end

end
