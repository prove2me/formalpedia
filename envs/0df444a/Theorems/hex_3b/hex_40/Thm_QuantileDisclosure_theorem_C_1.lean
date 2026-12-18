-- Prove2me | Theorems.hex_3b.hex_40.Thm_QuantileDisclosure_theorem_C_1
-- name    : QuantileDisclosure.theorem_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:00.3812+00:00
-- url     : https://prove2.me/theorems/3b406387-7db0-5dc2-a9bd-f3c528785dac
-- title:
--   Theorem C.1 (corrected: repeated thresholds) — every quality partition has ratio two
-- statement:
--   For every $K\ge1$, Rqd over the declared K-quality partition class equals two, and every member has worst-case ratio exactly two.
--
--   Differences from the source:
--   - generalization: the printed split-fraction construction with weak thresholds → every policy deterministic on open threshold intervals with arbitrary splitting of threshold atoms; reason: repeated printed thresholds can allocate total atom mass two, while this superset is well-defined and the proof uses only open intervals
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
--   - encoding: real ratios Opt/Rev (or E_F h / E_G h) with an implicit zero convention → ratios in [0,infinity] with 0/0 = 0; reason: zero instances have numerator and denominator both zero and do not affect any supremum or infimum here
-- source:
--   arXiv:2602.01066v1, Theorem C.1, p. 40 (PDF 40)

import Definitions.hex_6e.hex_2a.Def_QuantileDisclosure_Model

open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Theorem C.1 (p. 40), for the declared well-defined class allowing
repeated quality thresholds. -/
theorem theorem_C_1 (K : ℕ) (hK : 0 < K) :
    rqd (KQualityPolicies K hK) = 2 ∧
      ∀ Φ : DisclosurePolicy, Φ ∈ KQualityPolicies K hK → worstCaseRatio Φ = 2 := by sorry

end QuantileDisclosure
