-- Prove2me | Theorems.hex_26.hex_41.Thm_QuantileDisclosure_corollary_3_6
-- name    : QuantileDisclosure.corollary_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:22.256697+00:00
-- url     : https://prove2.me/theorems/2641ee1d-7b7a-5a50-8b57-3808a7879964
-- title:
--   Corollary 3.6 — full information, factor two, and tightness
-- statement:
--   Full information attains Opt. Every signaling scheme earns at least half of Opt. For every finite K-quality partition and every $\varepsilon\in(0,1)$, an instance attains factor at least $2/(1+\varepsilon)$.
--
--   Differences from the source:
--   - generalization: every undefined monotone-partition scheme earns half of Opt → every signaling scheme earns half of Opt; reason: a seller may ignore signals and Jensen plus the K=1 result gives the bound
--   - reading: tight for every finite monotone-partition scheme → epsilon-tight for every K-quality partition; reason: page 14 points to Appendix C, while the broader literal reading contradicts Corollary 3.5
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
-- source:
--   arXiv:2602.01066v1, Corollary 3.6, pp. 13-14 (PDF 13-14)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Corollary 3.6 (pp. 13--14), with the declared reading of the undefined
"monotone-partition" phrase. -/
theorem corollary_3_6 :
    (∀ (v : Valuation), IsLinearValuation v →
      ∀ (F D : ProbabilityMeasure Quality) (S : SignalingScheme F),
        IsFullInformation S → schemeRevenue v D S = optimalRevenue v F D) ∧
    (∀ (v : Valuation), IsLinearValuation v →
      ∀ (F D : ProbabilityMeasure Quality) (S : SignalingScheme F),
        optimalRevenue v F D ≤ 2 * schemeRevenue v D S) ∧
    ∀ (K : ℕ) (hK : 0 < K) (W : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
      IsKQualityPolicy hK W Φ →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (v : Valuation) (F D : ProbabilityMeasure Quality),
          IsLinearValuation v ∧
          ENNReal.ofReal (2 / (1 + ε)) * policyRevenue v F D Φ ≤ optimalRevenue v F D := by sorry

end QuantileDisclosure
