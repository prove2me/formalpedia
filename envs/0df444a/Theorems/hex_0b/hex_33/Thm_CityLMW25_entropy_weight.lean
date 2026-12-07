-- Prove2me | Theorems.hex_0b.hex_33.Thm_CityLMW25_entropy_weight
-- name    : CityLMW25.entropy_weight
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T15:59:56.708528+00:00
-- url     : https://prove2.me/theorems/0b33b0be-7150-52fe-9a18-5def38e71075
-- title:
--   Entropy of a low-weight string
-- statement:
--   Let $\Omega$ be a finite type, $N\in\mathbb N$, $X:\Omega\to\{0,1\}^N$, and $0\le\varepsilon\le\tfrac12$. If the expected Hamming weight of $X$ under uniform $\omega$ is at most $\varepsilon N$, i.e.
--   $$\sum_{\omega\in\Omega}\mathrm{weight}(X(\omega))\le\varepsilon\,N\,|\Omega|,$$
--   then $\mathrm{entropy}(X)\le h(\varepsilon)\,N$.
--
--   **Formalization Note** CHR17 states $h(\varepsilon)N+O(\log N)$; the additive term is not needed.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **Entropy of a low-weight string (CHR17 Claim 4; LMW25 Claim 5.10.2), sharp form.** If a
random `N`-bit string has expected Hamming weight at most `ε N` with `0 ≤ ε ≤ 1/2`, its entropy
is at most `h(ε) N` bits. (The source states `h(ε) N + O(log N)`.) -/
theorem entropy_weight {Ω : Type} [Fintype Ω] {N : ℕ} (X : Ω → Fin N → Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hw : ∑ ω, (weight (X ω) : ℝ) ≤ ε * N * Fintype.card Ω) :
    entropy X ≤ hb ε * N := by
  sorry

end CityLMW25
