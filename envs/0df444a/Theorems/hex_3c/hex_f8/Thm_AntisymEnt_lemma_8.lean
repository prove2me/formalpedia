-- Prove2me | Theorems.hex_3c.hex_f8.Thm_AntisymEnt_lemma_8
-- name    : AntisymEnt.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:06.979245+00:00
-- url     : https://prove2.me/theorems/3cf8cfca-d251-573a-a639-348abf7949d2
-- title:
--   Lemma 8 — the maximal purity equals a maximum over separable twirled states $\Omega=\sum_yp_y\rho_{y_1}\otimes\cdots\otimes\rho_{y_n}$
-- statement:
--   For $d\ge3$ and every $n$,
--   $$\max_{|\psi\rangle_{A^nB^n}\in(\wedge^2)^{\otimes n}}\operatorname{Tr}\psi_{A^n}^2=\max\operatorname{Tr}\Omega_{A^nB^nA'^nB'^n}(F_{A^n:A'^n}\otimes1_{B^nB'^n}),\qquad(12)$$
--   where the maximum on the right is over the states
--   $$\Omega=\sum_{y\in\{[1111],[22],[211]\}^n}p_{y_1\dots y_n}\rho_{y_1}\otimes\cdots\otimes\rho_{y_n}\qquad(13)$$
--   that are separable across the cut $A^nB^n:A'^nB'^n$; $p$ is a probability distribution symmetric under interchange of the positions, vanishing when the number of $[211]$'s is odd, and $\rho_y$ are the states (A5)-(A7), proportional to the projectors onto the components of Lemma 14. Both maxima are attained.
--
--   Differences from the source:
--   - encoding: max on the right of (12) → sSup over the feasible weights p, plus a feasible p attaining it; reason: states the maximum and its attainment
--   - reading: d unrestricted in the statement → d ≥ 3; reason: the lemma refers to the decomposition of Lemma 14, which is stated for d ≥ 3
--   - reading: labels y ∈ {[1111],[22],[211]}^n for every d ≥ 3 → for d = 3, p vanishes on strings containing [1111]; reason: V_[1111] = 0 and ρ_[1111] does not exist for d = 3 (Lemma 14; proof of Corollary 10)
--   - encoding: n copies, n ≥ 1 → every n : ℕ; reason: n = 0 is the trivial one-dimensional case, where both sides are equal; no case of the paper changes
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 8, p. 8

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory
import Definitions.hex_45.hex_84.Def_AntisymEnt_Relaxation

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 8** (arXiv:0910.4151v5, p. 8, Eqs. (12)-(13)). For `d ≥ 3` and every `n`, the maximal
purity `P_n(d) = max { Tr ψ_{A^n}² : ψ ∈ (∧²ℂ^d)^{⊗n}, ‖ψ‖ = 1 }` equals the maximum of
`Tr Ω (F_{A^n:A'^n} ⊗ 1_{B^nB'^n})` over the states `Ω = Σ_y p_y ρ_{y_1} ⊗ ⋯ ⊗ ρ_{y_n}` (13) that are
separable across `A^nB^n : A'^nB'^n`, where `p` is a probability distribution on
`{[1111],[22],[211]}^n`, symmetric under permuting positions, vanishing when the number of
`[211]`'s is odd (and, for `d = 3`, on strings containing `[1111]`, whose space is `0`). The
maximum is attained. -/
theorem lemma_8 (d n : ℕ) (hd : 3 ≤ d) :
    maxPurity n d = sSup (lemma8Value d n '' {p | Lemma8Feasible d n p}) ∧
      ∃ p, Lemma8Feasible d n p ∧ lemma8Value d n p = maxPurity n d := by sorry

end AntisymEnt
