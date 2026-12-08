-- Prove2me | Theorems.hex_42.hex_b3.Thm_HamSimLCU_lemma_5
-- name    : HamSimLCU.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:20.234455+00:00
-- url     : https://prove2.me/theorems/42b3c9e0-174a-550a-9b79-d8fcae83735c
-- title:
--   Lemma 5 — $|C_q|\le\sqrt2\,k^{3/2}e^{2k(1+\log(\eta)/2-\gamma)}$ for $q\le k$, with $\eta\approx0.3081$
-- statement:
--   Let $\eta=\max_{x\in[0,1)}x^2/((1+x)^{1+x}(1-x)^{1-x})$. The maximum is attained and $0.30805\le\eta<0.30815$ ($\eta\approx0.3081$). If $e^{2\gamma(k+1)}\ge2k^2$, the coefficients (17) of Definition 1 satisfy, for all $1\le q\le k$,
--   $$|C_q|\le\sqrt2\,k^{3/2}e^{2k(1+\log(\eta)/2-\gamma)}.$$
--
--   Differences from the source:
--   - generalization: γ with e^{γ(k+1)} an integer (Definition 1) → every real γ with e^{2γ(k+1)} ≥ 2k², (17) read with the real number e^{2γ(k+1)}; reason: the proof uses only e^{2γ(k+1)} ≥ 2k²; the integer case is a special case
--   - reading: η := max … ≈ 0.3081 → η = sup over [0,1), the supremum is attained, and 0.30805 ≤ η < 0.30815; reason: the maximum exists; '≈ 0.3081' is a four-digit rounding
--   - encoding: 1 ≤ q < k + 1 → q : Fin (k+1) with q.val < k (0-based); reason: re-indexing
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 5, p. 6

import Mathlib
import Definitions.hex_85.hex_45.Def_HamSimLCU_MultiProduct

/-!
# Lemma 5 (arXiv:1202.5822v1, p. 6)

If `e^{2γ(k+1)} ≥ 2k²`, then for all `1 ≤ q < k + 1` the coefficients of Definition 1 satisfy
`|C_q| ≤ √2 k^{3/2} e^{2k(1 + log(η)/2 − γ)}`, where
`η = max_{λ∈[0,1)} λ²/((1+λ)^{1+λ}(1−λ)^{1−λ}) ≈ 0.3081` (the maximum is attained and `η` rounds
to `0.3081`).
-/

namespace HamSimLCU

theorem lemma_5 (k : ℕ) (γ : ℝ) (hγ : 2 * (k : ℝ) ^ 2 ≤ Real.exp (2 * γ * ((k : ℝ) + 1))) :
    (∃ x ∈ Set.Ico (0 : ℝ) 1, etaFun x = eta) ∧ (0.30805 : ℝ) ≤ eta ∧ eta < 0.30815 ∧
    ∀ q : Fin (k + 1), q.val < k →
      |coeff17 k γ q| ≤
        Real.sqrt 2 * (k : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (2 * k * (1 + Real.log eta / 2 - γ)) := by sorry

end HamSimLCU
