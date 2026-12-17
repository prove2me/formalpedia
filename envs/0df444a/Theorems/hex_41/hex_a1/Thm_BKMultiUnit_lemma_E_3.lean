-- Prove2me | Theorems.hex_41.hex_a1.Thm_BKMultiUnit_lemma_E_3
-- name    : BKMultiUnit.lemma_E_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:25.11112+00:00
-- url     : https://prove2.me/theorems/41a1d0fc-349a-5d42-85d0-2f9609fcd6b7
-- title:
--   Lemma E.3 — for r ∈ [5/4, 2], RevVCG_{n:n+t_n}(r) ≥ n (n ≥ 594)
-- statement:
--   **Lemma E.3.** For any $n\ge594$ and $r\in[5/4,2]$, with $t_n=\lceil(e^{1/e}-1)n+1.05\ln n\rceil$,
--   $$\mathrm{RevVCG}_{n:n+t_n}(r)\ \ge\ n,$$
--   where values are i.i.d. from $F_{(0,r)}$.
--
--   Differences from the source:
--   - encoding: RevVCG_{n:n+t_n}(r): the VCG revenue (a real number) with n units, n + t_n buyers and values from F_(0,r) → revVCG n (n + tn n) (truncExp r), compared in ℝ≥0∞; reason: these revenues are finite, so the ℝ≥0∞ order is the real order; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.3, p. 40

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Lemma E.3** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma E.3, p. 40 (PDF p. 40)). For any
`n ≥ 594` and `r ∈ [5/4, 2]`, with `t_n ≜ ⌈(e^{1/e} − 1) n + 1.05 ln n⌉`,
`RevVCG_{n:n+t_n}(r) ≥ n`.

Formalization Note. `RevVCG_{n:n+t_n}(r) = revVCG n (n + tn n) (truncExp r)` (values from `F_(0,r)`),
compared with `n` in `ℝ≥0∞`. -/
theorem lemma_E_3 (n : ℕ) (hn : 594 ≤ n) (r : ℝ) (hr : r ∈ Set.Icc (5 / 4 : ℝ) 2) :
    (n : ℝ≥0∞) ≤ revVCG n (n + tn n) (truncExp r) := by sorry

end BKMultiUnit
