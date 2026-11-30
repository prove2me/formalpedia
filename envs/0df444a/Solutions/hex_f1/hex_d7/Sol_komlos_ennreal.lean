-- Prove2me | solution 1 for komlos_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:59:26.914612+00:00
-- url     : https://prove2.me/submissions/2ddc8738-4df8-4952-b128-1a35054e922a

import Theorems.hex_77.hex_a9.Thm_komlos_forward_reciprocal_cauchy
import Theorems.hex_20.hex_22.Thm_komlos_reciprocal_cauchy_subsequence
import Mathlib.Analysis.Convex.Hull

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∃ (Y : ℕ → Ω → ℝ≥0∞) (Y_lim : Ω → ℝ≥0∞),
      (∀ n, Y n ∈ convexHull ℝ≥0∞ (Set.range fun m ↦ X (n + m))) ∧
      Measurable Y_lim ∧
      ∀ᵐ ω ∂P, Tendsto (Y · ω) atTop (𝓝 (Y_lim ω)) := by
  obtain ⟨Y, hY, hm, hc⟩ := komlos_forward_reciprocal_cauchy X hX (P := P)
  obtain ⟨u, L, hu, hL, ht⟩ := komlos_reciprocal_cauchy_subsequence Y hm hc
  refine ⟨fun n => Y (u n), L, ?_, hL, ht⟩
  intro n
  apply convexHull_mono (s := Set.range fun m => X (u n + m)) _ (hY (u n))
  rintro _ ⟨m, rfl⟩
  have hn := hu n
  refine ⟨u n - n + m, ?_⟩
  have he : n + (u n - n + m) = u n + m := by omega
  exact congrArg X he
