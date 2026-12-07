-- Prove2me | Theorems.hex_44.hex_ad.Thm_CityLMW25_no_split
-- name    : CityLMW25.no_split
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T19:47:51.555985+00:00
-- url     : https://prove2.me/theorems/44ad2ab8-a4b3-5429-bf07-30d82003d334
-- title:
--   No split-key SK-DEPIR with short query keys
-- statement:
--   Let $S$ be a split-key scheme with $N\ge1$ and locality $\ell\le N/20$. If $S$ is $\tfrac1{10}$-correct and $B_q$-query $\tfrac1{200}$-secure, then
--   $$B_q\ \le\ 200\,\log_2|K_q|.$$
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **No split-key SK-DEPIR with short query keys (LMW25 Lemma 5.6), concrete form.** A split-key
scheme with `N ≥ 1`, locality `ℓ ≤ N/20`, correctness error `≤ 1/10` and `Bq`-query
`1/200`-security has `Bq ≤ 200 · log₂ |K_qry|`. -/
theorem no_split {N M ℓ : ℕ} (S : SplitScheme N M ℓ) {Bq : ℕ} (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct (1 / 10)) (hs : S.SKSecure Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * Real.logb 2 (Fintype.card S.Kq) := by
  sorry

end CityLMW25
