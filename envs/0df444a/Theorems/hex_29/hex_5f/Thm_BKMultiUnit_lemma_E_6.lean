-- Prove2me | Theorems.hex_29.hex_5f.Thm_BKMultiUnit_lemma_E_6
-- name    : BKMultiUnit.lemma_E_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:09.992478+00:00
-- url     : https://prove2.me/theorems/295f2f5e-407f-5bc4-a21c-f4af1dc34347
-- title:
--   Lemma E.6 — RevVCG_{n:n+t_n}(e) ≥ n + 8 (n ≥ 594)
-- statement:
--   **Lemma E.6.** For any $n\ge594$, with $t_n=\lceil(e^{1/e}-1)n+1.05\ln n\rceil$,
--   $$\mathrm{RevVCG}_{n:n+t_n}(e)\ \ge\ n+8,$$
--   where values are i.i.d. from the $e$-truncated exponential distribution $F_{(0,e)}$. The constant is the printed $8$ (the proof of Theorem 3.2 quotes $n+1$, which this implies).
--
--   Differences from the source:
--   - encoding: RevVCG_{n:n+t_n}(r): the VCG revenue (a real number) with n units, n + t_n buyers and values from F_(0,r) → revVCG n (n + tn n) (truncExp r), compared in ℝ≥0∞; reason: these revenues are finite, so the ℝ≥0∞ order is the real order; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.6, p. 43

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Lemma E.6** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma E.6, p. 43 (PDF p. 43)). For any
`n ≥ 594`, with `t_n ≜ ⌈(e^{1/e} − 1) n + 1.05 ln n⌉`, `RevVCG_{n:n+t_n}(e) ≥ n + 8`.

Formalization Note. `RevVCG_{n:n+t_n}(e) = revVCG n (n + tn n) (truncExp e)` (values from `F_(0,e)`),
compared in `ℝ≥0∞`. The printed constant `8` is kept (the proof of Theorem 3.2, p. 47, quotes
`n + 1`, which the printed statement implies). -/
theorem lemma_E_6 (n : ℕ) (hn : 594 ≤ n) :
    (n : ℝ≥0∞) + 8 ≤ revVCG n (n + tn n) (truncExp (Real.exp 1)) := by sorry

end BKMultiUnit
