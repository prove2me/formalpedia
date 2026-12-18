-- Prove2me | Theorems.hex_46.hex_58.Thm_QSpeedupDepth_lemma_4_2
-- name    : QSpeedupDepth.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:07.511148+00:00
-- url     : https://prove2.me/theorems/46586ac5-50e0-5e4e-a206-2a2ddcd12414
-- title:
--   Lemma 4.2 (p. 7): Conjecture 1 holds for nonadaptive algorithms, W_i ≥ Ω(1/(t ln(1/δ)))
-- statement:
--   There is an absolute $c>0$ such that for all $N$, $t\ge1$, every nonadaptive $t$-query algorithm $A$ (one round of $t$ parallel queries) with $\delta=\min\{\Pr[\mathrm{Acc}_f],\Pr[\mathrm{Rej}_f]\}>0$ has a coordinate $i$ with $W_i(x)\ge c/(t(1+\ln(1/\delta)))$ for every $x$ (for $d=1$ the weights do not depend on $x$).
--
--   Differences from the source:
--   - reading: log(1/δ) inside the bound → 1 + log(1/δ) (natural log); reason: δ ≤ 1/2 here, so 1 + ln(1/δ) ≤ (1 + 1/ln 2)·ln(1/δ) and the two forms agree up to the absolute constants
--   - reading: Ω(1/(t ln(1/δ))) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ := min{Pr[Acc_f], Pr[Rej_f]} (bound degenerates to 0 at δ = 0) → hypothesis 0 < A.deltaAR; reason: at δ = 0 the printed bound is 0 (log(1/δ) = ∞) and the claim is empty, while Lean's log 0 = 0 would turn it into a false claim
--   - encoding: nonadaptive t-query algorithm with weights W_i → ParallelQueryAlg N t 1, the bound for every x; reason: a nonadaptive algorithm makes its t queries in one round; W_i(x) does not depend on x (p. 7)
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 4.2, p. 7

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 4.2** (Conjecture 1 for nonadaptive algorithms; arXiv:2608.19158v1, p. 7). A nonadaptive
`t`-query algorithm (one round of `t` parallel queries) with `δ = min{Pr[Acc_f], Pr[Rej_f]} > 0` has
a coordinate with `W_i ≥ c/(t (1 + ln(1/δ)))` (`c` absolute; `W_i` does not depend on `x`). -/
theorem lemma_4_2 : ∃ c : ℝ, 0 < c ∧ ∀ (N t : ℕ), 1 ≤ t → ∀ A : ParallelQueryAlg N t 1,
    0 < A.deltaAR → ∃ i : Fin N, ∀ x : Cube N,
      c / ((t : ℝ) * (1 + Real.log (1 / A.deltaAR))) ≤ A.W i x := by sorry

end QSpeedupDepth
