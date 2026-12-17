-- Prove2me | Theorems.hex_0c.hex_07.Thm_MmsApsXos_theorem_A_2
-- name    : MmsApsXos.theorem_A_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:30:49.93849+00:00
-- url     : https://prove2.me/theorems/0c075773-7d23-5311-93ec-2a6c6a820a47
-- title:
--   Algorithm 2 keeps β_n ≥ α for α ∈ [1/4, 3/11), n ≥ 11
-- statement:
--   Assume $\alpha\in[1/4,3/11)$ and $n\ge11$. For one XOS valuation with a normal-form APS-partition of entitlement $1/n$ and small items, every run of Algorithm 2 keeps the remaining value at least $\alpha$: after any $k\le n-1$ steps, $\beta_{k+1}\ge\alpha$; in particular $\beta_n\ge\alpha$.
--
--   Differences from the source:
--   - generalization: β_n, the remaining value of a run of Algorithm 2 → the remaining value after every partial run of k ≤ n − 1 steps; reason: includes the paper's k = n − 1 and also covers a run that could stop early, so the statement cannot hold vacuously; the paper's proof (Lemma A.7, β_i ≥ γ^i_n for every iteration) gives all k
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.2, p. 31

import Mathlib
import Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2

namespace MmsApsXos

/-- **Theorem A.2** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.2,
p. 31). Assume `α ∈ [1/4, 3/11)`. Then `β_n`, the remaining value after `n` steps of Algorithm 2
for `n` agents, satisfies `β_n ≥ α` for all `n ≥ 11`.

**Formalization Note.** Setting of Appendix A: one XOS valuation, an APS-partition of `Fin m`
with entitlement `1/n` in the normal form of Lemma A.2, small items (Claim A.1). `β_n` is the
value at the beginning of step `n` (p. 22: "the algorithm surely succeeds if β_n ≥ α"), i.e.
after `n − 1` allocations. The statement bounds the remaining value after every partial run of
`k ≤ n − 1` steps (paper index `β_{k+1}`), which includes the paper's `k = n − 1` and every run
that might stop earlier. -/
theorem theorem_A_2 (α : ℝ) (hα : 1 / 4 ≤ α) (hα' : α < 3 / 11) (n : ℕ) (hn : 11 ≤ n)
    {m : ℕ} (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v) (lam : Finset (Fin m) → ℝ)
    (hlam : IsNormalAPSPartition Finset.univ v (1 / (n : ℝ)) lam)
    (hsmall : SmallItems Finset.univ v α) (k : ℕ) (hk : k + 1 ≤ n) (Ms : ℕ → Finset (Fin m))
    (hrun : IsAlg2Run v lam α k Ms) :
    α ≤ alg2Beta v lam (Ms k) := by sorry

end MmsApsXos
