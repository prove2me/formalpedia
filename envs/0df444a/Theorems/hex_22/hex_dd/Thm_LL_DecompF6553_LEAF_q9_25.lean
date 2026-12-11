-- Prove2me | Theorems.hex_22.hex_dd.Thm_LL_DecompF6553_LEAF_q9_25
-- name    : LL_DecompF6553.LEAF_q9_25
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-08T11:46:16.580604+00:00
-- url     : https://prove2.me/theorems/22dd207e-bf31-5f73-9be2-a9704cfe81f9
-- title:
--   Sharp odd Pólya and Vinogradov bound for $9\le q\le25$ above the trivial range
-- statement:
--   Let $q$ be an integer with $9\le q\le 25$ and $q\not\equiv 2\pmod 4$, let $\chi$ be a primitive Dirichlet character modulo $q$ with $\chi(-1)\ne1$, and let $n$ be a natural number with $2n<q$ and $n>B(q)$, where $B(q)=\frac{\sqrt q}{\pi}\big(\frac12\log q+\log\log q+\frac{17}{10}\big)$ with natural logarithms. Then $\big|\sum_{m=1}^{n}\chi(m)\big|\le B(q)$.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897v4, explicit Pólya and Vinogradov input of the major arc chapter

import Mathlib

open Real Finset

namespace LL_DecompF6553
theorem LEAF_q9_25 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq9 : 9 ≤ q) (hq25 : q ≤ 25) (hq4 : q % 4 ≠ 2)
    (n : ℕ) (hn : 2 * n < q)
    (hbig : sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) < n) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by sorry
end LL_DecompF6553
