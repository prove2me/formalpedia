-- Prove2me | solution 1 for Kakutani1941.FixedPoint.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:55:23.176724+00:00
-- url     : https://prove2.me/submissions/bc206d37-5df3-47c3-9a5f-8b1ffa2ebb94

import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point

open Kakutani1941.FixedPoint

theorem solution {m r : ℕ} (v : Fin (r + 1) → EuclideanSpace ℝ (Fin m))
    (_hv : AffineIndependent ℝ v)
    (Φ : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (hΦ : ∀ x ∈ convexHull ℝ (Set.range v),
      IsClosedConvexSubset (convexHull ℝ (Set.range v)) (Φ x))
    (hΦne : ∀ x ∈ convexHull ℝ (Set.range v), (Φ x).Nonempty)
    (husc : IsUpperSemicontinuous (convexHull ℝ (Set.range v)) Φ) :
    ∃ x₀ ∈ convexHull ℝ (Set.range v), x₀ ∈ Φ x₀ := by
  have hc := (Set.finite_range v).isCompact_convexHull ℝ
  have hn : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨v 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  exact kakutani_fixed_point hc.isBounded hc.isClosed (convex_convexHull ℝ _) hn Φ hΦ hΦne husc
