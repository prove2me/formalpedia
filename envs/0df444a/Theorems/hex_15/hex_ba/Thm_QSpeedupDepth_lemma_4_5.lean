-- Prove2me | Theorems.hex_15.hex_ba.Thm_QSpeedupDepth_lemma_4_5
-- name    : QSpeedupDepth.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:18.307077+00:00
-- url     : https://prove2.me/theorems/15babdd5-716b-54e7-afbd-f77550e4d939
-- title:
--   Lemma 4.5 (p. 9): inductive step, Pr[w_i^(r) ≥ 4γ_r] ≤ Pr[max_{r'<r}‖w^(r')‖_∞ ≥ γ_{r−1}] + exp(−Ω(γ_r²/(γ_{r−1} r⁴ t)))
-- statement:
--   There is an absolute $c>0$ such that for every $t$-parallel $d$-round algorithm, $i\in[N]$, $r\in\{2,\dots,d\}$ and reals $\gamma_r,\gamma_{r-1}$ with $\mathbb E_x[w_i^{(r)}(x)]\le\gamma_r$:
--   $$\Pr_x[w_i^{(r)}(x)\ge4\gamma_r]\le\Pr_x\big[\exists r'\le r-1,\ \exists j:\ w_j^{(r')}(x)\ge\gamma_{r-1}\big]+\exp\Big(-\frac{c\,\gamma_r^2}{\gamma_{r-1}r^4t}\Big).$$
--
--   Differences from the source:
--   - reading: Ω(·) in the exponent → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: max_{r′≤r−1} ‖w^{(r′)}(x)‖_∞ ≥ γ_{r−1} → ∃ r′ ∈ [1, r−1], ∃ j, w_j^{(r′)}(x) ≥ γ_{r−1}; reason: same event
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 4.5, p. 9

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 4.5** (inductive step; arXiv:2608.19158v1, p. 9). For a `t`-parallel `d`-round algorithm,
`i ∈ [N]`, `r ∈ {2, …, d}` with `E_x[w_i^{(r)}(x)] ≤ γ_r`, and any `γ_{r−1}`:
`Pr_x[w_i^{(r)}(x) ≥ 4γ_r] ≤ Pr_x[max_{r' ≤ r−1} ‖w^{(r')}(x)‖_∞ ≥ γ_{r−1}] + exp(−c γ_r²/(γ_{r−1} r⁴ t))`
(`c` absolute). -/
theorem lemma_4_5 : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ),
    2 ≤ r → r ≤ d → ∀ γr γr' : ℝ, EX (fun x => A.w i r x) ≤ γr →
      prX (fun x => 4 * γr ≤ A.w i r x) ≤
        prX (fun x => ∃ r' ∈ Finset.Icc 1 (r - 1), ∃ j : Fin N, γr' ≤ A.w j r' x) +
          Real.exp (-(c * γr ^ 2 / (γr' * (r : ℝ) ^ 4 * t))) := by sorry

end QSpeedupDepth
