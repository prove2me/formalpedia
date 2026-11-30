-- Prove2me | Theorems.hex_11.hex_d4.Thm_ChenCapacityTerminals_Exact_Sched_threshold_over_rate
-- name    : ChenCapacityTerminals.Exact.Sched.threshold_over_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:48:55.924154+00:00
-- url     : https://prove2.me/theorems/11d4187c-cbba-56b5-8e95-f89c4139556d
-- title:
--   Theorem 1.1 proof: $U/\eta_d=8d(3+\lceil\log_2 n\rceil)t_d\le 16(3+\lceil\log_2 n\rceil)(M/n)d^2$
-- statement:
--   This is the identity and bound for $U/\eta_d$ in the proof of Theorem 1.1 (Section 4).
--
--   Let $L>0$, $d\ge 1$, $n\ge 1$ and $M\ge n$, and let $\ell$ stand for $\lceil\log_2 n\rceil$. With the weighted separator threshold $t_d=\lceil Md/n\rceil$ and the rate
--   $$\eta_d=\frac{L}{4d(3+\ell)\,t_d}$$
--   of Corollary 4.1, and with the batching threshold $U=2L$, we have
--   $$\frac U{\eta_d}=8d(3+\ell)\,t_d\qquad\text{and}\qquad 8d(3+\ell)\,t_d\le 16(3+\ell)\,\frac Mn\,d^2 .$$
--
--   This is the display "$U/\eta_d=8d(3+\lceil\log_2 n\rceil)t_d=\widetilde O((M/n)d^2)$" of the paper. Through the third part of Lemma 3.1, it bounds the size of every region in the batching recursion.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Theorem 1.1: 'By the definition of the rate, at every scale U/ηd = 8d(3 + ⌈log2 n⌉)td = Õ((M/n)d²)', with ηd and td from Corollary 4.1.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

theorem threshold_over_rate (L : ℝ) (hL : 0 < L) (d n M l : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hM : n ≤ M) :
    (2 * L) / (L / (4 * d * (3 + l) * ⌈(M * d : ℝ) / n⌉₊)) =
        8 * d * (3 + l) * ⌈(M * d : ℝ) / n⌉₊ ∧
    8 * (d : ℝ) * (3 + l) * ⌈(M * d : ℝ) / n⌉₊ ≤ 16 * (3 + l) * ((M : ℝ) / n) * (d : ℝ) ^ 2 := by sorry

end ChenCapacityTerminals.Exact.Sched
