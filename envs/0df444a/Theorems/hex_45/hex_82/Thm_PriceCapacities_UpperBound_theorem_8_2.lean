-- Prove2me | Theorems.hex_45.hex_82.Thm_PriceCapacities_UpperBound_theorem_8_2
-- name    : PriceCapacities.UpperBound.theorem_8_2
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:03:50.505059+00:00
-- url     : https://prove2.me/theorems/45829876-9d80-551c-980e-4a565474a3cb
-- title:
--   Theorem 8.2 — Bounded-pseudodimension k-median assuming Dudley
-- statement:
--   Assume Dudley's inequality. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in a metric space of distance pseudodimension at most $q$ admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O\!\left(k(q+1)\varepsilon^{-2}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Theorem 8.2 (repository formulation). https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/8b06a8828641f2f764dd8476ae5be2dea3b0a3be/CapacitatedCoresetsUpperBounds/MainTheorems.lean#L1452

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound

theorem theorem_8_2 (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDistPseudoDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound
