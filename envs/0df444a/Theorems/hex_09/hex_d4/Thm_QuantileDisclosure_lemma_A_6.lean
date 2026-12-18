-- Prove2me | Theorems.hex_09.hex_d4.Thm_QuantileDisclosure_lemma_A_6
-- name    : QuantileDisclosure.lemma_A_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:00.826544+00:00
-- url     : https://prove2.me/theorems/09d463ca-fd21-5741-af49-d1513df218f6
-- title:
--   Lemma A.6 — tight CMRS no-information instance
-- statement:
--   For every $\varepsilon\in(0,1)$ there is a CMRS instance on which Opt is at least $2/(1+\varepsilon)$ times no-information revenue.
--
--   Differences from the source:
--   - reading: Assumption 2 (CMRS): v increasing in quality with the printed ratio of type-derivatives equal to tau(omega1)/tau(omega2) → v non-decreasing in quality, differentiable in type on [0,1], and dv/dtheta(theta,omega1)*tau(omega2) = dv/dtheta(theta,omega2)*tau(omega1) for some tau not identically zero (IsCMRS); reason: the paper calls theta*omega and theta(1-omega)+omega CMRS (pp. 32, 36), which are constant in quality at a boundary type and have zero type-derivatives where the printed ratio is undefined; the cross-multiplied form is the separability the proof of Lemma A.3 uses
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
-- source:
--   arXiv:2602.01066v1, Lemma A.6, p. 36 (PDF 36)

import Definitions.hex_24.hex_7e.Def_QuantileDisclosure_Cmrs

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma A.6 (p. 36). -/
theorem lemma_A_6 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (v : Valuation) (F D : ProbabilityMeasure Quality) (S : SignalingScheme F),
      IsCMRS v ∧ IsNoInformation S ∧
      ENNReal.ofReal (2 / (1 + ε)) * schemeRevenue v D S ≤ optimalRevenue v F D := by sorry

end QuantileDisclosure
