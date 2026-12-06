-- Prove2me | Theorems.hex_0f.hex_ea.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_postWidder
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_postWidder
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T18:05:36.170308+00:00
-- url     : https://prove2.me/theorems/0fea45f0-7d1f-5aa1-b48e-c255027d2898
-- title:
--   KEY chain leaf KEY-PW (corrected, repair R1): Post-Widder approximant measures at fractional steps — support and weak mass bound for the density-free pushforward
-- statement:
--   Leaf KEY-PW of the KEY (Post–Widder) chain inside B3' (changeOfVariables), Track A Bernstein extension build, in CORRECTED form under repair R1 (2026-12-06). This node supersedes the KEY-PW statement printed in the build's decomposition document: that print carried B3-COV's u⁻¹ density in the approximant pushforward, and its mass clause is FALSE in substance in both strong and weak form — deciding countermodel f = e^(−θ), x = 1, m = 2, where the density version has mass 4e⁻² − 3e⁻³ = 0.39198 > e⁻¹ = f(1) (the u⁻¹ density does not preserve mass; its mass tends to the (−1)-moment of the representing measure, not to f(x)). The falsified print was never published (falsify-first caught it pre-publication). Repair R1, adopted here: the pushforward is DENSITY-FREE, σ′_{x,m} = (−log)∗(γ_{x,m} restricted to (0,∞)), and the mass clause is the weak form σ′ univ ≤ f(x), with deficit exactly the node-0 weight w m 0 (σ′ univ = f(x) − w m 0). The corrected statement was re-validated on the full falsify grid (f ≡ 1, f = 1/(1+θ), f = e^(−θ); x ∈ {0.3, 0.7, 1, 1.5, 2.3, 5}; m = 1..6; mpmath 40 dps): weak mass clause holds at 108/108 points, deficit identity exact to ~1e-41. Downstream compatibility was checked clause by clause: KEY-TIGHT (universally quantified over the measure sequence; consumes exactly this weak ≤ clause and the support clause) and KEY-CONV (γ-side throughout) both stand unamended — the repair is absorbed at assembly-note level only. The leaf itself is support + mass bookkeeping of the Post–Widder approximants: γ_{x,m} is the explicit Hausdorff approximant measure of the shifted sequence k ↦ f(x+k) (binomial weights from the level-(m−k) difference sums, nonneg by KEY-SHIFT, total mass f(x) by binomial inversion); the (0,∞)-restriction kills exactly the node-0 atom, and −log sends (0,1] into [0,∞).
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY/Post-Widder chain leaf KEY-PW, corrected under repair R1, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_postWidder :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ x : ℝ, 0 < x → ∀ m : ℕ,
      (Measure.map (fun u : ℝ => -Real.log u)
        ((∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + k + i))).toNNReal •
          Measure.dirac ((k : ℝ) / m)).restrict (Set.Ioi 0))) (Set.Iio 0) = 0 ∧
      (Measure.map (fun u : ℝ => -Real.log u)
        ((∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + k + i))).toNNReal •
          Measure.dirac ((k : ℝ) / m)).restrict (Set.Ioi 0))) Set.univ ≤ (f x).toNNReal := by
  sorry

end Kyprianou.Ch09
