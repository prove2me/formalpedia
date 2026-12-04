-- Prove2me | Theorems.hex_37.hex_04.Thm_CityITPIR_kt_query_bound
-- name    : CityITPIR.kt_query_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T04:00:51.260973+00:00
-- url     : https://prove2.me/theorems/3704001b-5d1c-5791-a909-3b34e333cb6b
-- title:
--   Query-length bound for 2-server PIR (Katz–Trevisan)
-- statement:
--   For every perfectly correct, perfectly private one-round 2-server PIR scheme for $n$-bit databases, with $\ell_s = \lceil\log_2|A_s|\rceil$ answer bits and query alphabets $Q_0,Q_1$,
--   $$n^2 \le 16\,(\ell_0+\ell_1)^2\,\min(|Q_0|,|Q_1|).$$
--   In particular each query has at least $2\log_2\big(n/(\ell_0+\ell_1)\big) - 4$ bits.
-- source:
--   Katz–Trevisan, On the efficiency of local decoding procedures for error-correcting codes, STOC 2000, Theorem 6; restated for PIR as Theorem 9 of Wehner–de Wolf, Improved lower bounds for locally decodable codes and private information retrieval, ICALP 2005, https://arxiv.org/abs/quant-ph/0403140

import Definitions.hex_3c.hex_3b.Def_CityITPIR

namespace CityITPIR

/-- **Query-length bound for 2-server PIR (Katz–Trevisan 2000, Theorem 6; as restated by
Wehner–de Wolf, Theorem 9).** Every perfectly correct, perfectly private one-round 2-server PIR
scheme for `n`-bit databases with `ℓ₀`- and `ℓ₁`-bit answers has, for each server, a query
alphabet of size at least `(n / (4 (ℓ₀ + ℓ₁)))²`: `n² ≤ 16 (ℓ₀ + ℓ₁)² · min(|Q₀|, |Q₁|)`, i.e. every
query has at least `2 log₂ (n / (ℓ₀ + ℓ₁)) − 4` bits. -/
theorem kt_query_bound {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Q A : Fin 2 → Type}
    [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct) (hp : P.Private) :
    n ^ 2 ≤ 16 * (Nat.clog 2 (Fintype.card (A 0)) + Nat.clog 2 (Fintype.card (A 1))) ^ 2 *
      min (Fintype.card (Q 0)) (Fintype.card (Q 1)) := by sorry

end CityITPIR
