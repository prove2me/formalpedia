-- Prove2me | Theorems.hex_14.hex_63.Thm_BKMultiUnit_lemma_E_4
-- name    : BKMultiUnit.lemma_E_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:15.265488+00:00
-- url     : https://prove2.me/theorems/1463eae0-4496-531d-b39c-23b22923e407
-- title:
--   Lemma E.4 — for r ∈ [2, e/(1+1/n)], RevVCG_{n:n+t_n}(r) ≥ RevVCG_{n:n+t_n}(e/(1+1/n)) (n ≥ 594)
-- statement:
--   **Lemma E.4.** For any $n\ge594$ and $r\in[2,e/(1+1/n)]$, with $t_n=\lceil(e^{1/e}-1)n+1.05\ln n\rceil$,
--   $$\mathrm{RevVCG}_{n:n+t_n}(r)\ \ge\ \mathrm{RevVCG}_{n:n+t_n}\bigl(e/(1+1/n)\bigr),$$
--   where $\mathrm{RevVCG}_{n:n+t_n}(r)$ is the VCG revenue under $F_{(0,r)}$.
--
--   Differences from the source:
--   - encoding: RevVCG_{n:n+t_n}(r): the VCG revenue (a real number) with n units, n + t_n buyers and values from F_(0,r) → revVCG n (n + tn n) (truncExp r), compared in ℝ≥0∞; reason: these revenues are finite, so the ℝ≥0∞ order is the real order; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.4, p. 42

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Lemma E.4** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma E.4, p. 42 (PDF p. 42)). For any
`n ≥ 594` and `r ∈ [2, e/(1 + 1/n)]`, with `t_n ≜ ⌈(e^{1/e} − 1) n + 1.05 ln n⌉`,
`RevVCG_{n:n+t_n}(r) ≥ RevVCG_{n:n+t_n}(e/(1 + 1/n))`.

Formalization Note. `RevVCG_{n:n+t_n}(r) = revVCG n (n + tn n) (truncExp r)` (values from `F_(0,r)`),
compared in `ℝ≥0∞`. -/
theorem lemma_E_4 (n : ℕ) (hn : 594 ≤ n) (r : ℝ)
    (hr : r ∈ Set.Icc (2 : ℝ) (Real.exp 1 / (1 + 1 / (n : ℝ)))) :
    revVCG n (n + tn n) (truncExp (Real.exp 1 / (1 + 1 / (n : ℝ)))) ≤
      revVCG n (n + tn n) (truncExp r) := by sorry

end BKMultiUnit
