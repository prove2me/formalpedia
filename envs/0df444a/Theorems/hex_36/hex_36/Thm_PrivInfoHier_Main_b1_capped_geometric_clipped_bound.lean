-- Prove2me | Theorems.hex_36.hex_36.Thm_PrivInfoHier_Main_b1_capped_geometric_clipped_bound
-- name    : PrivInfoHier.Main.b1_capped_geometric_clipped_bound
-- status  : Open
-- author  : @madhavs
-- created : 2026-12-08T18:07:25.287605+00:00
-- url     : https://prove2.me/theorems/3636eb19-359f-58d8-9d41-0ee89c6cd60b
-- title:
--   Clipped utility of the safe prefix at an arbitrary finite horizon
-- statement:
--   For the Appendix B.1 safe-prefix rule capped at $N$, the worst-case $\delta$-clipped mean satisfies
--   $$U_\delta(T_N)\ge \frac{1-(1-\theta)^N}{\theta}-\delta N.$$
--   Under every database and request strategy, its mean is the sum of the $N$ geometric survival probabilities. Removing an upper quantile interval of length $\delta$ discards at most $\delta N$ from the integral, and normalization can only increase the retained integral. This finite-horizon estimate applies for every $0<\delta<1$.
-- source:
--   Finite-horizon adaptation of Taylor, Vippathalla and Coon, An Information Hierarchy of Privacy Filters and Odometers, Appendix B.1, pp. 17–18, arXiv:2611.03130v1, https://arxiv.org/abs/2611.03130v1

import Mathlib
import Definitions.hex_de.hex_04.Def_PrivInfoHier_Main_Model
import Definitions.hex_5a.hex_c6.Def_PrivInfoHier_Main_Filter
import Definitions.hex_0b.hex_b9.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

theorem b1_capped_geometric_clipped_bound (𝒳 ℛ : Type) [MeasurableSpace ℛ]
    (θ : Set.Ioo (0 : ℝ) 1) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let T : Unit × Path ℛ (B1Out 𝒳) → ℕ := fun ω =>
      sInf {k : ℕ | k = N ∨ ∃ j : ℕ, k = j + 1 ∧ (ω.2 j).2.e = true}
    ENNReal.ofReal ((1 - (1 - θ.1) ^ N) / θ.1 - δ * N) ≤
      filterClippedMean (b1Process 𝒳 ℛ θ) (Measure.dirac ()) T δ := by sorry

end PrivInfoHier.Main
