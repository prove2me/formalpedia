-- Prove2me | solution 1 for NullConeJT.dressed_metric_pullback
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:56:19.796947+00:00
-- url     : https://prove2.me/submissions/a6d6d38a-0198-448a-ab06-ebdb5e4d8f9d

import Mathlib.Geometry.Manifold.MFDeriv.Basic

open scoped Manifold

theorem solution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    {M S : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace S] [ChartedSpace K S]
    (f : M ≃ M) (X Xchanged : S → M)
    (covariant : Xchanged = (f.symm : M → M) ∘ X)
    (df : MDifferentiable I I (f : M → M)) (dXchanged : MDifferentiable J I Xchanged)
    (g : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (x : S) (v w : TangentSpace J x) :
    let pullF := fun (p : M) (a b : TangentSpace I p) =>
      g (f p) (mfderiv I I (f : M → M) p a) (mfderiv I I (f : M → M) p b)
    pullF (Xchanged x) (mfderiv J I Xchanged x v) (mfderiv J I Xchanged x w) =
      g (X x) (mfderiv J I X x v) (mfderiv J I X x w) := by
  have compose : (f : M → M) ∘ Xchanged = X := by
    ext x
    simp [covariant]
  dsimp only
  rw [← mfderiv_comp_apply x (df (Xchanged x)) (dXchanged x) v,
    ← mfderiv_comp_apply x (df (Xchanged x)) (dXchanged x) w]
  change g (((f : M → M) ∘ Xchanged) x)
    (mfderiv J I ((f : M → M) ∘ Xchanged) x v)
    (mfderiv J I ((f : M → M) ∘ Xchanged) x w) = _
  rw [compose]
