-- Prove2me | Theorems.hex_01.hex_11.Thm_BKMultiUnit_lemma_E_5
-- name    : BKMultiUnit.lemma_E_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:09.994236+00:00
-- url     : https://prove2.me/theorems/01112b9c-ce79-5d3e-a50e-9da79d4d9de3
-- title:
--   Lemma E.5 — for r ∈ [e/(1+1/n), e], RevVCG_{n:n+t_n}(r) ≥ RevVCG_{n:n+t_n}(e) − 8 (n ≥ 594)
-- statement:
--   **Lemma E.5.** For any $n\ge594$ and $r\in[e/(1+1/n),e]$, with $t_n=\lceil(e^{1/e}-1)n+1.05\ln n\rceil$,
--   $$\mathrm{RevVCG}_{n:n+t_n}(r)\ \ge\ \mathrm{RevVCG}_{n:n+t_n}(e)-8,$$
--   where $\mathrm{RevVCG}_{n:n+t_n}(r)$ is the VCG revenue under $F_{(0,r)}$. The constant is the printed $8$ (the proof of Theorem 3.2 on p. 47 quotes it as $1$; the printed lemma together with Lemma E.6's $n+8$ gives what that proof needs).
--
--   Differences from the source:
--   - encoding: RevVCG_{n:n+t_n}(r) ≥ RevVCG_{n:n+t_n}(e) − 8 (real numbers) → revVCG n (n + tn n) (truncExp e) ≤ revVCG n (n + tn n) (truncExp r) + 8 in ℝ≥0∞; reason: the revenues are finite, so A ≥ B − 8 ⇔ B ≤ A + 8; this avoids truncated ℝ≥0∞ subtraction; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.5, p. 42

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- **Lemma E.5** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma E.5, p. 42 (PDF p. 42)). For any
`n ≥ 594` and `r ∈ [e/(1 + 1/n), e]`, with `t_n ≜ ⌈(e^{1/e} − 1) n + 1.05 ln n⌉`,
`RevVCG_{n:n+t_n}(r) ≥ RevVCG_{n:n+t_n}(e) − 8`.

Formalization Note. `RevVCG_{n:n+t_n}(r) = revVCG n (n + tn n) (truncExp r)` (values from `F_(0,r)`).
The inequality `A ≥ B − 8` is written `B ≤ A + 8` in `ℝ≥0∞`, which is the same statement for these
finite revenues and avoids truncated subtraction. The printed constant `8` is kept (the proof of
Theorem 3.2 on p. 47 quotes it as `1`; the printed lemma with `8` together with Lemma E.6's `n + 8`
gives what that proof needs). -/
theorem lemma_E_5 (n : ℕ) (hn : 594 ≤ n) (r : ℝ)
    (hr : r ∈ Set.Icc (Real.exp 1 / (1 + 1 / (n : ℝ))) (Real.exp 1)) :
    revVCG n (n + tn n) (truncExp (Real.exp 1)) ≤ revVCG n (n + tn n) (truncExp r) + 8 := by sorry

end BKMultiUnit
