-- Prove2me | Theorems.hex_32.hex_27.Thm_AntisymEnt_lemma_9
-- name    : AntisymEnt.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:56.727069+00:00
-- url     : https://prove2.me/theorems/32272aa4-70a5-530c-a02d-0ad9e7c594eb
-- title:
--   Lemma 9 (corrected: third row of $T_d$) — the maximal purity is at most the LP value $\zeta_{n,d}$
-- statement:
--   For $d\ge3$ and every $n$,
--   $$\max_{|\psi\rangle_{A^nB^n}\in(\wedge^2)^{\otimes n}}\operatorname{Tr}\psi^2_{A^n}\le\zeta_{n,d}:=\max\ t^{\otimes n}\cdot p\quad\text{s.t. }p\ge0,\ \mathbf1\cdot p=1,\ T_d^{\otimes n}p\ge0,\qquad(14)$$
--   with $t=(-1,\tfrac12,0)$ and
--   $$T_d=\begin{pmatrix}1&1&-1\\-\frac{2(d+1)}{d-2}&1&\frac2{d-2}\\1+\frac{4(d+1)}{d(d-2)}-\frac2{d(d-1)}&1-\frac2d-\frac2{d(d-1)}&1-\frac4{d(d-2)}+\frac2{d(d-1)}\end{pmatrix}$$
--   (rows $\Psi,Q,\mathbb P$; columns $[1111],[22],[211]$; $-2-\frac6{d-2}=-\frac{2(d+1)}{d-2}$).
--
--   Differences from the source:
--   - correction: third row of T_d: (1 + 2(d²−d+1)/(d(d−1)(d−2)), 1 − (d+1)/(d(d−1)), 1 − (2d−3)/(d(d−1)(d−2))) → third row (1 + 4(d+1)/(d(d−2)) − 2/(d(d−1)), 1 − 2/d − 2/(d(d−1)), 1 − 4/(d(d−2)) + 2/(d(d−1))); reason: the ℙ-row is 1 − Tr ρ^Γ_y Ψ − Tr ρ^Γ_y Q; the printed row uses the printed Q of Lemma 17, which is half the projection (with the [211] sign error of Lemma 18), and its (3,3) entry also disagrees with the proof's own matrix on p. 11. The corrected row equals the true isotypic coefficients (numerical check d = 4, 5, 6: (10/3, 1/3, 2/3), (5/2, 1/2, 5/6), (21/10, 3/5, 9/10)). The Q-row is kept as printed: it is half of the projection row, and a positive row scaling does not change T_d^{⊗n}p ≥ 0. As d → ∞ the corrected matrix still tends to the printed T_∞
--   - encoding: max in (14) → sSup of the objective over the feasible set; reason: the feasible set is a nonempty polytope (it contains the indicator of [22]^n) on which the objective is at most 1, so the supremum is the maximum
--   - reading: d unrestricted in the statement → d ≥ 3; reason: Lemma 9 rests on Lemma 8 and Appendix A (d ≥ 3), and T_d has the factor 1/(d−2)
--   - encoding: n copies, n ≥ 1 → every n : ℕ; reason: n = 0 is the trivial one-dimensional case, where both sides are equal; no case of the paper changes
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 9, p. 10

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory
import Definitions.hex_45.hex_84.Def_AntisymEnt_Relaxation

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 9** (arXiv:0910.4151v5, p. 10, Eq. (14); corrected third row of `T_d`). For `d ≥ 3`
and every `n`, `P_n(d) ≤ ζ_{n,d} = max { t^{⊗n}·p : p ≥ 0, 1·p = 1, T_d^{⊗n} p ≥ 0 }` with
`t = (−1, ½, 0)` and `T_d = [[1, 1, −1], [−2(d+1)/(d−2), 1, 2/(d−2)],
[1 + 4(d+1)/(d(d−2)) − 2/(d(d−1)), 1 − 2/d − 2/(d(d−1)), 1 − 4/(d(d−2)) + 2/(d(d−1))]]`. -/
theorem lemma_9 (d n : ℕ) (hd : 3 ≤ d) : maxPurity n d ≤ zetaND n d := by sorry

end AntisymEnt
