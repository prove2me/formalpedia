-- Prove2me | Theorems.hex_2f.hex_11.Thm_SwitchingRegret_Dyadic_dyadic_counts
-- name    : SwitchingRegret.Dyadic.dyadic_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:04.095931+00:00
-- url     : https://prove2.me/theorems/2f11f7c6-dcb2-463b-8d65-638e83af5077
-- title:
--   Counting and laminarity of canonical dyadic intervals in $[T]$
-- statement:
--   Let $T\ge1$ and consider the canonical dyadic intervals $J_{k,h}=\{k2^h+1,\ldots,(k+1)2^h\}$ contained in $\{1,\ldots,T\}$. Then
--
--   1. there are at most $2T$ of them;
--   2. each satisfies $1\le \min J\le\max J\le T$ and $|J_{k,h}|=2^h$;
--   3. their total length is at most $T(\lfloor\log_2T\rfloor+1)$;
--   4. every round $t$ lies in at most $\lfloor\log_2T\rfloor+1$ of them;
--   5. any two of them are nested or disjoint;
--   6. distinct indices $(k,h)$ give distinct intervals.
--
--   These counts bound the number of active interval subroutines, the size of the continuation family $\mathcal J_j$ and the sum $\sum_{J}|J|$ appearing in $\Gamma_j$.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Section 3 eq. (4) and Appendices A.3, A.6

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem dyadic_counts (T : ℕ) (hT : 1 ≤ T) :
    (dyadics T).card ≤ 2 * T ∧
      (∀ J ∈ dyadics T, 1 ≤ first J ∧ first J ≤ last J ∧ last J ≤ T ∧
        (rounds J).card = 2 ^ J.2.val) ∧
      (∑ J ∈ dyadics T, ((rounds J).card : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 T : ℝ) + 1) ∧
      (∀ t, ((dyadics T).filter fun J => t ∈ rounds J).card ≤ Nat.log 2 T + 1) ∧
      (∀ J ∈ dyadics T, ∀ J' ∈ dyadics T,
        rounds J ⊆ rounds J' ∨ rounds J' ⊆ rounds J ∨ Disjoint (rounds J) (rounds J')) ∧
      (∀ J ∈ dyadics T, ∀ J' ∈ dyadics T, rounds J = rounds J' → J = J') := by sorry

end SwitchingRegret.Dyadic
