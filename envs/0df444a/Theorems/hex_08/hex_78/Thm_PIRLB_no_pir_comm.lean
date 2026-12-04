-- Prove2me | Theorems.hex_08.hex_78.Thm_PIRLB_no_pir_comm
-- name    : PIRLB.no_pir_comm
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:54:56.760748+00:00
-- url     : https://prove2.me/theorems/087822f0-9e1f-5fb7-8312-c19122e5194d
-- title:
--   Communication lower bound for communication-determined PIR
-- statement:
--   There is $N$ such that for all $n \ge N$ and all $k, s, t, q$, $\varepsilon$, $\delta$ with
--
--   $$
--   27 s \le k \le 0.19 n,\qquad 1000\log_2 n \le k,\qquad 2t \le n,\qquad \varepsilon \ge 2^{4-s},\qquad \delta \le \varepsilon/3 ,
--   $$
--
--   no scheme with parameters $(n,k,s)$ that has an oracle-free encoding, is communication-determined (its server's online oracle queries are a function of the oracle and the transcript), has transcripts fitting in $t$ bits and at most $q$ server oracle queries online, is $\varepsilon$-correct and $\delta$-private against adversaries making at most $q$ oracle queries.
--
--   Such schemes need more than $n/2$ bits of online communication, however much oracle work the server does.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem no_pir_comm : ∃ N : ℕ, ∀ n ≥ N, ∀ (k s t q : ℕ) (ε δ : ℝ) (P : Scheme n k s),
    27 * s ≤ k → (k : ℝ) ≤ 0.19 * n → 1000 * Real.logb 2 n ≤ k → 2 * t ≤ n →
    (2 : ℝ) ^ (4 - (s : ℤ)) ≤ ε → δ ≤ ε / 3 →
    P.OracleFree → P.CommDetermined → P.TranscriptBits t → P.SrvQueries q →
    P.Correct ε → ¬ P.Private δ q := by
  sorry

end PIRLB
