-- Prove2me | Theorems.hex_38.hex_ac.Thm_ContractMechDesigner_lemma_C_12_one
-- name    : ContractMechDesigner.lemma_C_12_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:01:08.189895+00:00
-- url     : https://prove2.me/theorems/38acc8a5-634d-53ed-b505-8662f21a8ed0
-- title:
--   Lemma C.12 with $k=1$: $U(\alpha) \ge r(1-\alpha)(1-(1-\Pr[w\ge r(1-\alpha)]/e)^n)$
-- statement:
--   This is the case $k = 1$ of Lemma C.12.
--
--   Consider $n$ agents with identical expected reward $r$ and identical contribution distribution $F$ that satisfies Assumption 2.3 and has a monotone hazard rate. For every linear contract $\alpha \in [0,1]$, the principal's utility $U(\alpha)$ satisfies
--
--   $$
--   U(\alpha) \;\ge\; r(1-\alpha)\left(1 - \Big(1 - \tfrac{1}{e}\Pr_{w\sim F}\big[w \ge r(1-\alpha)\big]\Big)^{n}\right).
--   $$
--
--   The bound compares the linear contract that leaves the principal the share $x = r(1-\alpha)$ with a posted price $x$: by Corollary C.11 (applied to the shifted law), each agent's contracted virtual value clears the threshold with probability at least $\frac1e \Pr[w \ge x]$. It is the main tool in the proofs of Theorems 4.2 and 4.3.
--
--   **Formalization Note.** The paper prints $1 - F(r(1-\alpha)) = \Pr[w > r(1-\alpha)]$; the statement uses $\Pr[w \ge r(1-\alpha)]$ (`survival`), which is at least as large, so this version is (weakly) stronger. The two agree except at an atom at the top of the support. Agents may have different reward profiles $\gamma_i$ with the same total $r$.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.12, p. 42 (PDF 43), case k = 1 displayed at the end of its proof, p. 43 (PDF 44)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem lemma_C_12_one {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : Assumption23 μ) (hmhr : IsMHR μ) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    r * (1 - α) * (1 - (1 - survival μ (r * (1 - α)) / Real.exp 1) ^ n) ≤
      principalUtility I (linearContract m α) := by sorry
end ContractMechDesigner
