-- Prove2me | Theorems.hex_07.hex_49.Thm_IncentInfoAcq_lemma_5
-- name    : IncentInfoAcq.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:01.93672+00:00
-- url     : https://prove2.me/theorems/0749d83a-1c53-584a-8b97-f2908d078092
-- title:
--   Lemma 5 — the maximum over reports defining $E(\lambda;t)$ is attained
-- statement:
--   For an admissible transfer $t$, every signal $s$ and precision $\lambda > 0$, the maximum
--   $$E(\lambda;t) = \max_{a\in\mathbb R} \int_{\mathbb R} t(\theta' - a)\,\phi(\theta'; s, \lambda)\,d\theta'$$
--   is well defined: some report $a$ attains the supremum.
--
--   Differences from the source:
--   - reading: E(λ; t) = max_a … is well-defined → some a attains the supremum over reports; reason: the proof shows exactly attainment (p. 42)
--   - encoding: precision λ → λ > 0; reason: φ(·; s, 0) is not a density; E(0; t) = 0 by footnote 12
--   - encoding: transfer t : ℝ → [0, 1] of θ − a with lim_{x→±∞} t(x) = 0 (p. 9) → IsAdmissible t: measurable, [0, 1]-valued, Tendsto t (cocompact ℝ) (𝓝 0); reason: measurability makes expected transfers integrals; the cocompact limit is the limit at ±∞
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 5, p. 41; proof pp. 41–42

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer

namespace IncentInfoAcq

/-- **Lemma 5** (arXiv:2410.13978v5, p. 41; proof pp. 41–42). For an admissible transfer `t`, every
signal `s` and precision `λ > 0`, the maximum `max_{a ∈ ℝ} ∫ t(θ′ − a) φ(θ′; s, λ) dθ′` defining
`E(λ; t)` is attained. -/
theorem lemma_5 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ) (ht : IsAdmissible t)
    (s lam : ℝ) (hlam : 0 < lam) :
    ∃ a : ℝ, ∀ a' : ℝ,
      ∫ θ', t (θ' - a') * sigDens ϕ θ' s lam ≤ ∫ θ', t (θ' - a) * sigDens ϕ θ' s lam := by sorry

end IncentInfoAcq
