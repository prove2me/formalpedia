-- Prove2me | Theorems.hex_43.hex_c7.Thm_PriceCapacities_UpperBound_Paper_theorem_8_2
-- name    : PriceCapacities.UpperBound.Paper.theorem_8_2
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:37:30.169198+00:00
-- url     : https://prove2.me/theorems/43c7aef0-ec65-478d-b4dc-2ca3b42c0514
-- title:
--   Theorem 8.2 — Bounded-pseudodimension k-median
-- statement:
--   For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in a metric space of distance pseudodimension at most $q$ admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O\!\left(k(q+1)\varepsilon^{-2}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   M. Prabhu, C. Schwiegelshohn, S. Shyam, The Price of Capacities for Clustering Coresets, Theorem 8.2. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Unconditional.lean#L43

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound.Paper

theorem theorem_8_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDistPseudoDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound.Paper
