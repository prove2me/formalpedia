-- Prove2me | Theorems.hex_0d.hex_bc.Thm_ContractMechDesigner_theorem_4_1_upper
-- name    : ContractMechDesigner.theorem_4_1_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:06:08.570854+00:00
-- url     : https://prove2.me/theorems/0dbcac77-8743-5a24-80f9-6b82cadf042a
-- title:
--   Regular, bounded support ratio $\kappa$: PoDM $=O(\log\kappa)$, PoA $=O((\log\kappa)^2)$ (Theorem 4.1, upper bounds)
-- statement:
--   **Upper bounds of Theorem 4.1.** There is an absolute constant $C>0$ with the following property. Consider $n\ge1$ agents with identical expected rewards $r$ whose contributions are i.i.d. with a law $F$ satisfying Assumption 2.3 (in particular $F$ is regular), with support $\operatorname{supp}(F)=[\underline w,\bar w]$, where $0<\underline w\le\bar w\le r$. If $\bar w\le\kappa\,\underline w$ for some $\kappa\ge1$, then
--
--   $$
--   U_{sb}\;\le\;C\,(1+\log\kappa)\,U^*,\qquad U_{fb}\;\le\;C\,(1+\log\kappa)^2\,U^*,
--   $$
--
--   where $U^*$ is the principal's optimal payoff over all contracts, $U_{sb}=\mathbb E[\max_i\phi(w_i)^+]$ is the second-best benchmark and $U_{fb}=\mathbb E[(\max_i w_i)^+]$ is the first-best benchmark.
--
--   These are the upper-bound halves of "the tight PoDM is $\Theta_\kappa(\log\kappa)$ and the tight PoA is $\Theta_\kappa((\log\kappa)^2)$": with a bounded support ratio, delegating to an intermediary costs the principal at most a logarithmic (respectively log-squared) factor.
--
--   **Formalization Note.** The bound is written with $1+\log\kappa$ in place of $\log\kappa$, which vanishes at $\kappa=1$, and with a single constant $C$ chosen before the instance.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.1, p. 18 (PDF 19); proof in §C.3, pp. 36–41 (PDF 37–42), Example C.2 p. 36

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem theorem_4_1_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} (I : Instance n m) (r w wbar κ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        0 < n → Assumption23 μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
        μ.support = Icc w wbar → 0 < w → w ≤ wbar → wbar ≤ r → 1 ≤ κ → wbar ≤ κ * w →
        secondBest μ n ≤ C * (1 + Real.log κ) * optimalPayoff I ∧
          firstBest μ n ≤ C * (1 + Real.log κ) ^ 2 * optimalPayoff I := by sorry
end ContractMechDesigner
