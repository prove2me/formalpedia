-- Prove2me | Theorems.hex_00.hex_47.Thm_ThreePrimes_sum_vonMangoldt_not_coprime_le
-- name    : ThreePrimes.sum_vonMangoldt_not_coprime_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:03.24884+00:00
-- url     : https://prove2.me/theorems/00477fc5-41f4-54e0-a8df-b1485b0d8dba
-- title:
--   Prime powers sharing a factor with q, crude bound
-- statement:
--   For $q \ge 1$ and $N \in \mathbb N$, $\sum_{1 \le n \le N,\ (n, q) > 1} \Lambda(n) \le q\log N$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/MajorArcs.lean#L76-L111

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n ≤ q * Real.log N := by sorry
