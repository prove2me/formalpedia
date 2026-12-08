-- Prove2me | Theorems.hex_13.hex_76.Thm_AntisymEnt_corollary_11
-- name    : AntisymEnt.corollary_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:06.736365+00:00
-- url     : https://prove2.me/theorems/13768159-4b9c-543c-9e9b-9af2bb57be2a
-- title:
--   Corollary 11 — $E_F(\alpha_d^{\otimes n})\ge-\log_2\zeta_n$ with the $d$-independent LP (18)
-- statement:
--   For every $d\ge2$ and $n$,
--   $$E_F(\alpha_d^{\otimes n})\ge-\log_2\zeta_n,$$
--   where
--   $$\zeta_n=\max\ t^{\otimes n}\cdot p=2^{-n}\sum_{y\in\{[1111],[22]\}^n}p_y(-2)^{|y|}\quad\text{s.t. }p\ge0,\ \mathbf1\cdot p\le1,\ -T^{\otimes n}p\le0,\qquad(18)$$
--   $T=\begin{pmatrix}-2&1\\1&1\end{pmatrix}$, $t=(-1,\tfrac12)$, and $p_y$ depends only on the number $|y|$ of $[1111]$'s. The identity $t^{\otimes n}\cdot p=2^{-n}\sum_yp_y(-2)^{|y|}$ holds for every $p$.
--
--   Differences from the source:
--   - reading: "for any d" → every d ≥ 2; reason: α_d is defined for d ≥ 2 (the paper's d × d setting); for d = 2, 3 the bound also holds since E_F(α_d^{⊗n}) = n and ζ_n ≥ 2^{−n}
--   - encoding: max in (18) → sSup of the objective over the feasible set; reason: the feasible set is nonempty (indicator of [22]^n) and the objective is at most 1 on it; it is a polytope, so the supremum is the maximum
--   - encoding: the displayed identity t^{⊗n}·p = 2^{−n} Σ p_y (−2)^{|y|} inside (18) → a separate clause (a) for every n and every p; reason: the identity is part of the printed definition of ζ_n
--   - encoding: n copies, n ≥ 1 → every n : ℕ; reason: n = 0 is the trivial one-dimensional case, where both sides are equal; no case of the paper changes
--   - encoding: E_F as a minimum over ensembles (Eq. (7)) → infimum over finite pure-state ensembles in [0, ∞]; reason: the minimum is attained, so the infimum is the same number
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Corollary 11, p. 12

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_45.hex_84.Def_AntisymEnt_Relaxation

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Corollary 11** (arXiv:0910.4151v5, p. 12, Eq. (18)). (a) `t^{⊗n}·p = 2^{−n} Σ_y p_y (−2)^{|y|}`
for `t = (−1, ½)`, `|y|` the number of `[1111]`'s; (b) for every `d ≥ 2` and `n`,
`E_F(α_d^{⊗n}) ≥ −log₂ ζ_n`, where `ζ_n = max { t^{⊗n}·p : p ≥ 0, 1·p ≤ 1, T^{⊗n} p ≥ 0, p_y depends
only on |y| }`, `T = [[−2, 1], [1, 1]]`. -/
theorem corollary_11 :
    (∀ (n : ℕ) (p : (Fin n → Lab2) → ℝ),
      lpObj tVec2 n p = (1 / 2 : ℝ) ^ n * ∑ y, p y * (-2 : ℝ) ^ count1111 y) ∧
    (∀ d n : ℕ, 2 ≤ d →
      ENNReal.ofReal (-Real.logb 2 (zetaN n)) ≤ entFormation (bipPow (alphaState d) n)) := by sorry

end AntisymEnt
