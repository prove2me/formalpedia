-- Prove2me | Theorems.hex_3d.hex_f3.Thm_CityITPIR_lee_six
-- name    : CityITPIR.lee_six
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T04:01:09.781639+00:00
-- url     : https://prove2.me/theorems/3df306bb-1842-54ad-968b-f88ad83338f4
-- title:
--   2-server IT-PIR requires $(6-o(1))\log n$ bits
-- statement:
--   For every $\varepsilon>0$ there is $N$ such that for every $n\ge N$ and every perfectly correct, perfectly private one-round 2-server PIR scheme for $n$-bit databases with $t$-bit queries and $\ell$-bit answers ($t$ and $\ell$ the longer of the two servers' query and answer lengths, $t=\max_s\lceil\log_2|Q_s|\rceil$, $\ell=\max_s\lceil\log_2|A_s|\rceil$), the total communication satisfies
--   $$C = 2(t+\ell) \ge (6-\varepsilon)\log_2 n.$$
-- source:
--   Keewoo Lee, Information-theoretic two-server PIR requires (6 − o(1)) log n bits of communication, https://eprint.iacr.org/2026/1959, main theorem; convention C = 2(t+ℓ) as in Wehner–de Wolf, Improved lower bounds for locally decodable codes and private information retrieval, ICALP 2005, https://arxiv.org/abs/quant-ph/0403140, Theorem 10

import Definitions.hex_3c.hex_3b.Def_CityITPIR

namespace CityITPIR

/-- **Lee 2026 (eprint 2026/1959): information-theoretic 2-server PIR requires
`(6 − o(1)) log n` bits.** For every `ε > 0` there is `N` such that every perfectly correct,
perfectly private one-round 2-server PIR scheme for `n ≥ N`-bit databases, with `t`-bit queries
and `ℓ`-bit answers (`t`, `ℓ` the longer of the two servers' query and answer lengths), has
total communication `C = 2(t + ℓ) ≥ (6 − ε) log₂ n` (the convention of Wehner–de Wolf). -/
theorem lee_six (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (Q A : Fin 2 → Type) [∀ s, Fintype (Q s)]
      [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
      (P : Scheme (Fin 2) (Fin n) Ω Q A), P.Correct → P.Private →
      (6 - ε) * Real.logb 2 n ≤
        2 * ((max (Nat.clog 2 (Fintype.card (Q 0))) (Nat.clog 2 (Fintype.card (Q 1))) +
          max (Nat.clog 2 (Fintype.card (A 0))) (Nat.clog 2 (Fintype.card (A 1))) : ℕ) : ℝ) := by sorry

end CityITPIR
