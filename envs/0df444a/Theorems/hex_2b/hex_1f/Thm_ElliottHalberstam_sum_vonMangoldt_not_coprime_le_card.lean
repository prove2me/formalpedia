-- Prove2me | Theorems.hex_2b.hex_1f.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le_card
-- name    : ElliottHalberstam.sum_vonMangoldt_not_coprime_le_card
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:51:15.181463+00:00
-- url     : https://prove2.me/theorems/2b1fbc6f-a50f-563c-ac56-a3946f234854
-- title:
--   Prime powers sharing a factor with q, counted by prime factors
-- statement:
--   For $q \ne 0$ and $N \in \mathbb N$,
--   $$\sum_{0 < n \le N,\ (n, q) > 1} \Lambda(n) \le \omega(q)\,\log N,$$
--   where $\omega(q)$ is the number of distinct prime factors of $q$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/PrimePowers.lean#L43-L62

import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.sum_vonMangoldt_not_coprime_le_card {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n ≤ q.primeFactors.card * Real.log N := by sorry
