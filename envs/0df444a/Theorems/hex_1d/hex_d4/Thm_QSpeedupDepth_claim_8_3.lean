-- Prove2me | Theorems.hex_1d.hex_d4.Thm_QSpeedupDepth_claim_8_3
-- name    : QSpeedupDepth.claim_8_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:44.076432+00:00
-- url     : https://prove2.me/theorems/1dd4ebd4-8d3b-5d22-b889-93d48da231b9
-- title:
--   Claim 8.3 (p. 33): Conjecture 1 implies a heavy coordinate of weight ≥ poly(εδ/t) for ε-deviations
-- statement:
--   If Conjecture 1 holds, there are absolute $c,C>0$ such that for all $N$, $t\ge1$, every $t$-query algorithm and $\varepsilon>0$, some $i$ has $\mathbb E_x[W_i(x)]\ge c(\varepsilon\delta/t)^C$, $\delta=\Pr_x[|f(x)-\mathbb Ef|\ge\varepsilon]$.
--
--   Differences from the source:
--   - reading: poly(εδ/t) as a lower bound → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: t-query quantum algorithm → ParallelQueryAlg N 1 t (1-parallel, t rounds); reason: a sequential t-query algorithm is a 1-parallel t-round algorithm (the paper's convention, §4 p. 7 and Claim A.1's proof p. 49)
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Claim 8.3, p. 33

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_e3.hex_a6.Def_QSpeedupDepth_Conjectures

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Claim 8.3** (small-deviation version of Conjecture 1; arXiv:2608.19158v1, p. 33). If Conjecture 1
holds, for any `ε > 0` every `t`-query algorithm has a variable with `E_x[W_i(x)] ≥ c (εδ/t)^C`,
`δ = Pr[|f(x) − E f| ≥ ε]` (`c, C` absolute). -/
theorem claim_8_3 : Conjecture1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N t : ℕ), 1 ≤ t →
    ∀ (A : ParallelQueryAlg N 1 t) (ε : ℝ), 0 < ε →
      ∃ i : Fin N, c * (ε * A.devProb ε / t) ^ C ≤ A.EW i := by sorry

end QSpeedupDepth
