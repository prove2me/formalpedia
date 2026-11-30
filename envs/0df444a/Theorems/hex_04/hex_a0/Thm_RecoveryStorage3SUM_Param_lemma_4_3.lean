-- Prove2me | Theorems.hex_04.hex_a0.Thm_RecoveryStorage3SUM_Param_lemma_4_3
-- name    : RecoveryStorage3SUM.Param.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:41:52.076057+00:00
-- url     : https://prove2.me/theorems/04a02002-e8d7-59fb-aefe-6bebfa994a69
-- title:
--   Expected squared load of a random run (parametric)
-- statement:
--   Fix constants $H,\kappa$. There is $C>0$ with the following property. Let $A,B$ be sets of $n$ integers bounded by $H(n+2)^\kappa$, and let $R$ be a sample covering all $\tau$-heavy values. Let $L\ge1$ and $2\le R_p\le(n+2)^5$. Draw a uniform prime $p\in[R_p,2R_p)$ and an independent uniform balanced partition $\pi$ of $A$ into $L$ parts. Then the squared load $\sum_{i,r}d_{i,r}^2$ satisfies
--
--   $$\mathbb E\Bigl[\sum_{i,r}d_{i,r}^2\Bigr]\le n^2+\frac{\tau n^2}{L}+\frac{C n^3\log(n+2)}{R_p}+\frac{C n^4\log(n+2)}{L R_p}.$$
--
--   Here $d_{i,r}$ is the number of unmarked pairs $(a,b)\in A_i\times B$ with $a+b\equiv_p r$.
--
--   This is a parametric version of the paper's Lemma 4.3. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.3 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open RecoveryStorage3SUM.Adaptive in
theorem lemma_4_3 (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (τ L Rp : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      HeavyCoveredP A B R τ → 1 ≤ L → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      unifAvg (primeSpaceP Rp ×ˢ balancedSpace A L) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) ≤
        (A.card : ℝ) ^ 2 + τ * (A.card : ℝ) ^ 2 / L + C * (A.card : ℝ) ^ 3 * Real.log ((A.card : ℝ) + 2) / Rp +
          C * (A.card : ℝ) ^ 4 * Real.log ((A.card : ℝ) + 2) / (L * Rp) := by sorry

end RecoveryStorage3SUM.Param
