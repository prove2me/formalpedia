-- Prove2me | Theorems.hex_10.hex_ef.Thm_LinTimeQEC_theorem_4
-- name    : LinTimeQEC.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:03.527634+00:00
-- url     : https://prove2.me/theorems/10efff06-3203-56ad-837d-ba5279fcc8a9
-- title:
--   Theorem 4 (p. 34): explicit lossless Z-graphs constructible in time poly(q)
-- statement:
--   For any $\varepsilon>0$ there is $k=k(\varepsilon)\in\mathbb N$ such that for any $\alpha>0$ and $\beta_1,\beta_2\in\mathbb N$ there is $d_0=d_0(\varepsilon,\alpha,\beta_1,\beta_2)$ such that for all integers $d_1,d_1',d_2\ge d_0$ with $\beta_1d_1=\beta_2d_1'$ and $(1-0.001)\alpha d_1<d_2<(1+0.001)\alpha d_1$ there are $\eta=\eta(k,d_1,d_1',d_2)>0$ (a function of $d_1,d_1',d_2$ chosen together with $k$, before $\alpha,\beta_1,\beta_2$), $q_0,D'\in\mathbb N$ and lossless Z-graphs $G_q$ with parameters $(n_q,m_q,kd_1,kd_2,\eta,\eta,\varepsilon,\varepsilon)$, $n_q=\beta_1q(q^2-1)D'/2$, $m_q=\beta_2q(q^2-1)D'/2$, for every prime $q\equiv1\bmod4$ with $q>q_0$, together with an algorithm (a Turing machine reading $q$ in unary) that outputs the edge lists of $G_q$ in time polynomial in $q$.
--
--   Differences from the source:
--   - reading: k = k(ε), d0 = d0(ε, α, β1, β2), η = η(k, d1, d1′, d2) → quantifier order ∃ k ∃ η : ℕ → ℕ → ℕ → ℝ ∀ α β1 β2 ∃ d0 ∀ d1 d1′ d2, 0 < η d1 d1′ d2 ∧ ∃ q0 D′ …, with η d1 d1′ d2 the expansion radius; reason: the dependencies named in the statement (η depends only on k and the three degrees, not on α, β1, β2)
--   - reading: d2 ∈ (1 ± 0.001)α · d1 → the open interval (1 − 0.001)αd1 < d2 < (1 + 0.001)αd1; reason: standard meaning of (1 ± c)x
--   - reading: "an explicit family … and an algorithm that takes q ∈ Q and in time poly(q) outputs G_q" → PolyTimeData: one Turing machine maps q (unary) to the edge-list encoding of G_q for q ∈ Q (and to the empty list for other q > q0) within a polynomial in q steps; reason: with q in unary, poly(q) is polynomial in the input length; deciding q ∈ Q takes poly(q) time, so the extra output on q ∉ Q changes nothing
--   - encoding: n_q = β1 q(q²−1)D′/2, m_q = β2 q(q²−1)D′/2 → natural-number expressions with truncated subtraction and division; reason: q ≥ 5 is odd, so q² − 1 ≥ 0 and q(q² − 1)D′ is even: the values are exact
-- source:
--   arXiv:2603.04543v2, Theorem 4, p. 34

import Mathlib
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_98.hex_3e.Def_FullRankSmallSetQLTC_IndependentChecks_Explicit

set_option autoImplicit false

namespace LinTimeQEC

open FullRankSmallSetQLTC.IndependentChecks

/-- **Theorem 4** (arXiv:2603.04543v2, p. 34). For any `ε > 0` there is `k = k(ε) ∈ ℕ` such
that for any `α > 0` and `β1, β2 ∈ ℕ` there is `d0 = d0(ε, α, β1, β2)` such that for all
integers `d1, d1′, d2 ≥ d0` with `β1 d1 = β2 d1′` and `d2 ∈ (1 ± 0.001) α d1` there are
`η = η(k, d1, d1′, d2) > 0` (a function of the degrees alone, chosen with `k` before `α`,
`β1`, `β2`), `q0, D′ ∈ ℕ` and an explicit family `{G_q}_{q ∈ Q}` of
`(n_q, m_q, Δ1, Δ2, η, η, ε, ε)` lossless Z-graphs indexed by
`Q = {q : q prime, q ≡ 1 mod 4, q > q0}`, with `n_q = β1 · q(q²−1)D′/2`,
`m_q = β2 · q(q²−1)D′/2`, `Δ1 = k d1`, `Δ2 = k d2`; and an algorithm that on input `q ∈ Q`
outputs `G_q` in time `poly(q)` (a Turing machine reading `q` in unary). -/
theorem theorem_4 (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ η : ℕ → ℕ → ℕ → ℝ,
      ∀ α : ℝ, 0 < α → ∀ β1 β2 : ℕ, 0 < β1 → 0 < β2 →
      ∃ d0 : ℕ, ∀ d1 d1' d2 : ℕ, d0 ≤ d1 → d0 ≤ d1' → d0 ≤ d2 → β1 * d1 = β2 * d1' →
        (1 - 0.001) * α * d1 < (d2 : ℝ) → (d2 : ℝ) < (1 + 0.001) * α * d1 →
        0 < η d1 d1' d2 ∧ ∃ q0 D' : ℕ, 0 < D' ∧
          ∃ G : (q : ℕ) → q.Prime → q % 4 = 1 → q0 < q →
              LosslessZGraph (β1 * (q * (q ^ 2 - 1) * D' / 2)) (β2 * (q * (q ^ 2 - 1) * D' / 2))
                (k * d1) (k * d2) (η d1 d1' d2) (η d1 d1' d2) ε ε,
            PolyTimeData (fun q => if h : q.Prime ∧ q % 4 = 1 ∧ q0 < q then
              (G q h.1 h.2.1 h.2.2).toZGraph.tokens else []) (q0 + 1) := by sorry

end LinTimeQEC
