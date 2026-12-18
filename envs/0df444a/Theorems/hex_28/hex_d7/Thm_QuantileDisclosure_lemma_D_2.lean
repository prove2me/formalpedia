-- Prove2me | Theorems.hex_28.hex_d7.Thm_QuantileDisclosure_lemma_D_2
-- name    : QuantileDisclosure.lemma_D_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:11.477739+00:00
-- url     : https://prove2.me/theorems/28d759c0-14c0-54bb-86cf-6680e02017cb
-- title:
--   Lemma D.2 (corrected: domain of lambda) — feasibility equivalence
-- statement:
--   For every $\Gamma>1$, some valid K-quantile profile has $\Gamma(\Phi_Q\mid\mathcal H)\le\Gamma$ if and only if $\Lambda_K(\Gamma)\ge1$.
--
--   Differences from the source:
--   - correction: $\lambda_\Gamma$ declared only on $[0,1]$ → the same formula on $[0,\infty)$; reason: this equivalence evaluates iterates beyond one
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
--   - encoding: the printed (non-unique) K-Quantile Partition kernel conditions → the comonotone generalized-inverse policy (uniform u, omega = F^{-1}(u), signal = bin of u); reason: the construction every proof uses; well defined at atoms, where the printed conditions are not unique
--   - encoding: real ratios Opt/Rev (or E_F h / E_G h) with an implicit zero convention → ratios in [0,infinity] with 0/0 = 0; reason: zero instances have numerator and denominator both zero and do not affect any supremum or infimum here
-- source:
--   arXiv:2602.01066v1, Lemma D.2, pp. 41-42 (PDF 41-42)

import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma D.2 (pp. 41--42), both directions. -/
theorem lemma_D_2 (K : ℕ) (hK : 0 < K) (Γ : ℝ) (hΓ : 1 < Γ) :
    (∃ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
      IsKQuantilePolicy hK Q Φ ∧ gamma Φ H ≤ ENNReal.ofReal Γ) ↔
      1 ≤ Lambda K Γ := by sorry

end QuantileDisclosure
