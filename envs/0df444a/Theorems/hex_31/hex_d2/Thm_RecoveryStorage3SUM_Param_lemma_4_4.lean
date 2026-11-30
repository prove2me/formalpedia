-- Prove2me | Theorems.hex_31.hex_d2.Thm_RecoveryStorage3SUM_Param_lemma_4_4
-- name    : RecoveryStorage3SUM.Param.lemma_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:24.001145+00:00
-- url     : https://prove2.me/theorems/31d2fb36-f369-4a75-9ef1-c78cb2c5a773
-- title:
--   Most accepted runs are clean for every target (parametric)
-- statement:
--   Fix constants $H,\kappa$. There is $C>0$ with the following property. Let $|A|=|B|=n$, with entries bounded by $H(n+2)^\kappa$, let $R\subseteq A$, and let $2\le R_p\le (n+2)^5$. Suppose at least half of the attempts pass the load check. Draw $J$ independent accepted runs. Then the probability that some target $c$ bounded by $H(n+2)^\kappa$ is clean in fewer than half of the runs is at most
--
--   $$\bigl(2H(n+2)^\kappa+1\bigr)\,2^J\Bigl(\frac{2C|R|\,n\log(n+2)}{R_p}\Bigr)^{\lfloor (J+1)/2\rfloor}.$$
--
--   This is a parametric version of the paper's Lemma 4.4. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.4 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open Classical RecoveryStorage3SUM.Adaptive in
theorem lemma_4_4 (H κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B R : Finset ℤ) (Rp θ J K L : ℕ), B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ⊆ A → 2 ≤ Rp → (Rp : ℝ) ≤ ((A.card : ℝ) + 2) ^ 5 →
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) →
      unifProb (acceptedRunsP A B R Rp θ J K L)
        (fun runs => ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
          J ≤ 2 * (Finset.univ.filter fun j : Fin J => CleanFor B R (runs j).1 c).card) ≤
        (2 * H * ((A.card : ℝ) + 2) ^ κ + 1) * 2 ^ J *
          (2 * C * R.card * A.card * Real.log ((A.card : ℝ) + 2) / Rp) ^ ((J + 1) / 2) := by sorry

end RecoveryStorage3SUM.Param
