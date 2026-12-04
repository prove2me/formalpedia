-- Prove2me | Theorems.hex_18.hex_f5.Thm_PIRLB_no_pir_perfect
-- name    : PIRLB.no_pir_perfect
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:55:06.727328+00:00
-- url     : https://prove2.me/theorems/18f57b38-2f5e-5f2b-acfa-2d89a279a931
-- title:
--   Download lower bound for perfectly private PIR
-- statement:
--   There is $N$ such that for all $n \ge N$ and all $k, s, t, q$, $\varepsilon$ with
--
--   $$
--   27 s \le k \le 0.19 n,\qquad 1000\log_2 n \le k,\qquad 2t \le n,\qquad \varepsilon \ge 2^{4-s},
--   $$
--
--   no scheme with parameters $(n,k,s)$ whose client is deterministic in the online phase, whose server messages fit in $t$ bits, and whose client-side replay makes at most $q$ oracle queries is both $\varepsilon$-correct and perfectly private against adversaries making at most $q$ oracle queries.
--
--   No restriction is placed on the encoding. Such schemes need more than $n/2$ bits of online download.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem no_pir_perfect : ∃ N : ℕ, ∀ n ≥ N, ∀ (k s t q : ℕ) (ε : ℝ) (P : Scheme n k s),
    27 * s ≤ k → (k : ℝ) ≤ 0.19 * n → 1000 * Real.logb 2 n ≤ k → 2 * t ≤ n →
    (2 : ℝ) ^ (4 - (s : ℤ)) ≤ ε →
    Subsingleton P.ΩC → P.DownloadBits t → P.ClientQueries q → P.Correct ε →
    ¬ P.Private 0 q := by
  sorry

end PIRLB
