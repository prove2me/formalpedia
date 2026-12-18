-- Prove2me | Theorems.hex_2f.hex_89.Thm_DoubleDiagonal_theorem_1
-- name    : DoubleDiagonal.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:50.997693+00:00
-- url     : https://prove2.me/theorems/2f892b20-0bcc-56cc-bfd1-db32c84ce809
-- title:
--   Theorem 1 — main result: DD vs TSRN bias and the threshold a*(α_L)
-- statement:
--   Under Assumption 2: (i) for every $a>0$ and $\alpha_L\in(0,1)$, $\mathrm{Bias}_{DD}(\varepsilon)<0$ for all sufficiently small $\varepsilon>0$; (ii) $\mathrm{Bias}_{TSRN}(\varepsilon)>0$ for all sufficiently small $\varepsilon>0$; (iii) for every $\alpha_L\in(0,1)$, $a^*(\alpha_L)>0$ has the threshold property (every $a\in(0,a^*)$ gives $|\mathrm{Bias}_{DD}(\varepsilon)|<|\mathrm{Bias}_{TSRN}(\varepsilon)|$ and every $a>a^*$ gives $|\mathrm{Bias}_{DD}(\varepsilon)|>|\mathrm{Bias}_{TSRN}(\varepsilon)|$, each for all sufficiently small $\varepsilon>0$), and every $b>0$ with the threshold property equals $a^*(\alpha_L)$; (iv) $a^*(1/2)=4/3+8\sqrt7/21\approx2.34$, so for $\alpha_L=1/2$ and every $a\in(0,2]$, $|\mathrm{Bias}_{DD}(\varepsilon)|<|\mathrm{Bias}_{TSRN}(\varepsilon)|$ for all sufficiently small $\varepsilon>0$; (v) $a^*$ is differentiable at every $\alpha_L\in(0,1)$ with $da^*/d\alpha_L<0$.
--
--   Differences from the source:
--   - reading: (iii) "there is a unique a*(α_L) > 0 … with the following property"; (iv)-(v) about that a* → thresholdA α_L (the zero of Ψ, Theorem 4) has the property and every b > 0 with the property equals it; reason: the paper uses the one symbol a*(α_L) for the threshold of Theorem 1 and the zero of Ψ in Theorem 4 (§7.4); the Lean states ∃! together with this identification
--   - reading: (iv) "DD's bias is smaller whenever the outside option is at most about twice as attractive as platform options" → for α_L = 1/2 and every a ∈ (0, 2], |Bias_DD(ε)| < |Bias_TSRN(ε)| for all sufficiently small ε > 0; reason: platform propensity is 1, so "at most twice as attractive" is a ≤ 2 < a*(1/2) ≈ 2.34; "≈ 2.34" is commentary
--   - encoding: a*(α_L), the unique zero of Ψ(·, α_L) on (0, ∞) → thresholdA α_L, a chosen a > 0 with Ψ(a, α_L) = 0 (Classical.epsilon); reason: Theorem 4 proves the zero exists and is unique, so the choice is the paper's a*(α_L)
--   - encoding: Ψ = ℬ_DD + ℬ_TSRN with ℬ derivatives (Definition 3, §7.4) → Ψ built from derivWithin within ε ≥ 0; reason: derivWithin is the derivative whenever it exists; its existence is asserted in Theorems 2 and 3
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Theorem 1, pp. 11-12 (PDF 11-12)

import Mathlib
import Definitions.hex_19.hex_12.Def_DoubleDiagonal_Threshold

namespace DoubleDiagonal

/-- Theorem 1 (Main Result; arXiv:2610.41294v1, pp. 11–12).  Under Assumption 2:
(i) for every `a > 0`, `α_L ∈ (0, 1)`: `Bias_DD(ε) < 0` for all sufficiently small `ε > 0`;
(ii) `Bias_TSRN(ε) > 0` for all sufficiently small `ε > 0`;
(iii) for every `α_L ∈ (0, 1)` there is a unique `a*(α_L) > 0` (not depending on `ε`) with the
threshold property (`a < a*` gives `|Bias_DD(ε)| < |Bias_TSRN(ε)|`, `a > a*` the reverse, for all
sufficiently small `ε > 0`), and it is the zero `thresholdA α_L` of `Ψ(·, α_L)`;
(iv) `a*(1/2) = 4/3 + 8√7/21`, so for `α_L = 1/2` DD's bias is smaller whenever `a ≤ 2`;
(v) `da*/dα_L < 0` for all `α_L ∈ (0, 1)`. -/
theorem theorem_1 :
    (∀ a αL : ℝ, 0 < a → αL ∈ Set.Ioo (0 : ℝ) 1 →
      (∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, biasDD a αL ε < 0) ∧
      (∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < biasTSRN a αL ε)) ∧
    (∀ αL ∈ Set.Ioo (0 : ℝ) 1,
      0 < thresholdA αL ∧ IsBiasThreshold αL (thresholdA αL) ∧
      ∀ b : ℝ, 0 < b → IsBiasThreshold αL b → b = thresholdA αL) ∧
    thresholdA (1 / 2) = 4 / 3 + 8 * Real.sqrt 7 / 21 ∧
    (∀ a : ℝ, 0 < a → a ≤ 2 →
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a (1 / 2) ε| < |biasTSRN a (1 / 2) ε|) ∧
    (∀ αL ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, d < 0 ∧ HasDerivAt thresholdA d αL) := by sorry

end DoubleDiagonal
