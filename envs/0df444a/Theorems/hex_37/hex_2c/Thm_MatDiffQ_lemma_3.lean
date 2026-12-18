-- Prove2me | Theorems.hex_37.hex_2c.Thm_MatDiffQ_lemma_3
-- name    : MatDiffQ.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:23.512623+00:00
-- url     : https://prove2.me/theorems/372c57b2-30a2-5270-aa5d-4a08dda4e7a2
-- title:
--   Lemma 3 — N_A ≤ e²(M/t)∫₀ᵗ‖e^{sA}x‖²ds + R‖e^{tA}x‖², M = ⌈ta⌉
-- statement:
--   Let $t\ge0$, $a>0$ with $\|A\|\le a$, $M=\lceil ta\rceil$ and $R\in\mathbb N$. Then $N_A=\sum_{m<M}\|e^{tmA/M}x\|^2+R\|e^{tA}x\|^2\le e^2\frac Mt\int_0^tds\,\|e^{sA}x\|^2+R\|e^{tA}x\|^2$ for every vector $x$.
--
--   Differences from the source:
--   - encoding: |x_in⟩ (a normalized state) and t ≥ 0 → any vector x; at t = 0 both sides are R‖x‖² (M = 0 and M/t = 0/0 = 0); reason: the inequality is homogeneous in x; the t = 0 case holds under Lean's convention and is the paper's degenerate case
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 3, p. 10

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 3** (Norm of the history state; arXiv:2605.16195v1, p. 10). Let `t ≥ 0`, `a > 0`
with `‖A‖ ≤ a`, and `M = ⌈ta⌉`. Then
`N_A = ∑_{m<M} ‖e^{tmA/M} x‖² + R‖e^{tA} x‖² ≤ e² (M/t) ∫₀ᵗ ds ‖e^{sA} x‖² + R‖e^{tA} x‖²`.
(At `t = 0` both sides equal `R‖x‖²`, with `M/t = 0/0 = 0`.) -/
theorem lemma_3 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (a t : ℝ)
    (ha : 0 < a) (hA : specNorm A ≤ a) (ht : 0 ≤ t) (R : ℕ) (x : ι → ℂ) :
    normHist A t ⌈t * a⌉₊ R x ≤
      Real.exp 2 * ((⌈t * a⌉₊ : ℝ) / t) * (∫ s in (0 : ℝ)..t, vnorm (expT s A *ᵥ x) ^ 2) +
        R * vnorm (expT t A *ᵥ x) ^ 2 := by sorry

end MatDiffQ
