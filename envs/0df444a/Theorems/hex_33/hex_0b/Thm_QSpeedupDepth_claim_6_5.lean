-- Prove2me | Theorems.hex_33.hex_0b.Thm_QSpeedupDepth_claim_6_5
-- name    : QSpeedupDepth.claim_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:56.868915+00:00
-- url     : https://prove2.me/theorems/330b39e6-22cd-5faa-b1f6-f04cab9b1922
-- title:
--   Claim 6.5 (p. 21): goodness is preserved w.h.p. (corrected: weight bound for every coordinate)
-- statement:
--   There is an absolute $c>0$ such that for all $N$, $t\ge1$, every $t$-parallel $d$-round algorithm, $\delta\in(0,1]$, $r\in\{2,\dots,d\}$ and $\gamma_r$: if $\mathbb E_x[w_j^{(r)}(x)]\le\gamma_r$ for every $j\in[N]$ and $\gamma_{r-1}=c\gamma_r^2/(r^4t(1+\ln(N/\delta)))$, then
--   $$\Pr\big[\mathrm{Bad}^{(\le r)}(4\gamma_r)\cap\mathrm{Good}^{(\le r-1)}(\gamma_{r-1})\big]\le\delta,$$
--   with $\mathrm{Good}^{(\le r)}(\gamma)=\{x: w_i^{(r')}(x)\le\gamma\ \forall r'\in[r],i\in[N]\}$ and $\mathrm{Bad}^{(\le r)}$ its complement.
--
--   Differences from the source:
--   - correction: Fix i ∈ [N]; suppose E_x[w_i^{(r)}(x)] ≤ γ_r → E_x[w_j^{(r)}(x)] ≤ γ_r for every j ∈ [N]; reason: the conclusion involves Bad^{(≤r)}(4γ_r), i.e. every coordinate; the proof (p. 22) union-bounds over all i using the hypothesis for each i, and the only use (§6.3.1) has it for all i from regularity; with one coordinate the claim fails when another coordinate is heavy on every input
--   - reading: ln(N/δ) → 1 + ln(N/δ); reason: for N ≥ 2 and δ ≤ 1 the two agree up to the absolute constant; for N = 1 every weight is 1 and the claim is trivial
--   - reading: γ_{r−1} := O(…) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ → δ ∈ (0, 1]; reason: for δ > 1 the claim is trivial
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Claim 6.5, p. 21

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Claim 6.5** (inductive step; arXiv:2608.19158v1, p. 21; corrected hypothesis). For
`r ∈ {2, …, d}`, if `E_x[w_j^{(r)}(x)] ≤ γ_r` for every `j ∈ [N]` and
`γ_{r−1} = c γ_r²/(r⁴ t (1 + ln(N/δ)))`, then
`Pr[Bad^{(≤r)}(4γ_r) ∩ Good^{(≤r−1)}(γ_{r−1})] ≤ δ` (`c` absolute, `δ ∈ (0, 1]`). -/
theorem claim_6_5 : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ), 1 ≤ t → ∀ (A : ParallelQueryAlg N t d) (δ : ℝ),
    0 < δ → δ ≤ 1 → ∀ r : ℕ, 2 ≤ r → r ≤ d → ∀ γr : ℝ, (∀ j : Fin N, EX (fun x => A.w j r x) ≤ γr) →
      prSet (A.BadLe r (4 * γr) ∩
          A.GoodLe (r - 1) (c * γr ^ 2 / ((r : ℝ) ^ 4 * t * (1 + Real.log (N / δ))))) ≤ δ := by sorry

end QSpeedupDepth
