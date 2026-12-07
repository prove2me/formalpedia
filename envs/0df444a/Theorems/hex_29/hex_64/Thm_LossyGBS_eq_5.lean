-- Prove2me | Theorems.hex_29.hex_64.Thm_LossyGBS_eq_5
-- name    : LossyGBS.eq_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:10.197311+00:00
-- url     : https://prove2.me/theorems/2964ce1f-41f6-5ad3-9064-b8c54fa205f4
-- title:
--   Eq. (5) — the lossy pair violates the classical constraint: $p_{11}-p_{20}-p_{02}=n_0\eta^2/[1+n_0(2\eta-\eta^2)]^2$
-- statement:
--   Let $r>0$, let $N$ be even with $M\ge N$, and let $0\le\eta\le1$. For one pair of the family $V_N$ of Theorem 1, let $p_{jk}$ be the probability under the target $P_{\eta,V_N}$ that its two outputs record $j$ and $k$ photons. Write $D_\eta=1+n_0(2\eta-\eta^2)$, $\beta=n_0\eta(1-\eta)/D_\eta$ and $\kappa=n_0\eta^2/D_\eta$.
--
--   1. **Generating function** (Eq. (S1)). For real $|z|,|w|\le1$,
--   $$\sum_{j,k}p_{jk}z^jw^k=\frac{1}{1+n_0[1-(1-\eta+\eta z)(1-\eta+\eta w)]}=\frac{D_\eta^{-1}}{1-\beta(z+w)-\kappa zw}.$$
--   2. **The two relevant probabilities.** $p_{11}=A=(2\beta^2+\kappa)/D_\eta$ and $p_{20}+p_{02}=B=2\beta^2/D_\eta$.
--   3. **The violation.**
--   $$p_{11}-p_{20}-p_{02}=\frac{n_0\eta^2}{[1+n_0(2\eta-\eta^2)]^2},$$
--   which is strictly positive for $0<\eta\le1$.
--
--   The violation is of order $\eta^2$ and involves no unbounded moment; it drives the lower bound of Theorem 1.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: outputs and inputs labelled 1, …, M; pair a uses inputs and outputs 2a − 1, 2a → Fin M (0-based); pair a uses 2a, 2a + 1; reason: relabelling only
--   - reading: generating function G(z, w) of one pair (Eq. (S1)) → HasSum of ∑ p_{jk} z^j w^k for real |z|, |w| ≤ 1, for the marginal of the target on the outputs of pair a; reason: the series converges absolutely there and determines the pair law; the pair law is derived from the model, not postulated
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (5), p. 2; SM p. 1 (PDF 7), Eq. (S1)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (5)** with the generating function **(S1)** (arXiv:2610.06526v1, p. 2; SM p. 1, PDF 7).
Let `r > 0`, `N` even, `M ≥ N`, `0 ≤ η ≤ 1`, and let `p_{jk}` be the probability that the two
outputs `2a, 2a+1` of one pair of the family `V_N` record `j` and `k` photons under `P_{η,V_N}`.
Then for real `|z|, |w| ≤ 1`
`∑_{j,k} p_{jk} z^j w^k = 1/(1 + n₀[1 − (1 − η + ηz)(1 − η + ηw)]) = D_η⁻¹/(1 − β(z + w) − κzw)`,
`p₁₁ = A = (2β² + κ)/D_η`, `p₂₀ + p₀₂ = B = 2β²/D_η`, and
`p₁₁ − p₂₀ − p₀₂ = n₀η²/[1 + n₀(2η − η²)]²`, which is `> 0` for `η > 0`. -/
theorem eq_5 (r : ℝ) (hr : 0 < r) (N M : ℕ) (hN : Even N) (hNM : N ≤ M) (a : ℕ)
    (ha : 2 * a + 1 < N) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let p : ℕ → ℕ → ℝ := twoModeMarginal (targetLaw r η (pairIsometry M N))
      ⟨2 * a, by omega⟩ ⟨2 * a + 1, by omega⟩
    (∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 →
      HasSum (fun jk : ℕ × ℕ => p jk.1 jk.2 * z ^ jk.1 * w ^ jk.2)
          (1 / (1 + n0 r * (1 - (1 - η + η * z) * (1 - η + η * w)))) ∧
        1 / (1 + n0 r * (1 - (1 - η + η * z) * (1 - η + η * w))) =
          (pairD r η)⁻¹ / (1 - pairBeta r η * (z + w) - pairKappa r η * z * w)) ∧
    p 1 1 = pairA r η ∧ p 2 0 + p 0 2 = pairB r η ∧
    p 1 1 - p 2 0 - p 0 2 = n0 r * η ^ 2 / (1 + n0 r * (2 * η - η ^ 2)) ^ 2 ∧
    (0 < η → 0 < p 1 1 - p 2 0 - p 0 2) := by sorry

end LossyGBS
