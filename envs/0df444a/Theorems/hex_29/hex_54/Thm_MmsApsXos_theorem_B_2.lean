-- Prove2me | Theorems.hex_29.hex_54.Thm_MmsApsXos_theorem_B_2
-- name    : MmsApsXos.theorem_B_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:15.965471+00:00
-- url     : https://prove2.me/theorems/2954b088-e60d-56c0-88dc-9da96ebc7aa4
-- title:
--   Algorithm 3 keeps every active agent's value ≥ α + (α*−α)/2 w.p. ≥ 1 − 1/n
-- statement:
--   Let $\alpha\in(1/4,\alpha^*)$, $\alpha^*$ the solution of $\frac{(12\alpha-3)\ln(3\alpha)}{1-3\alpha}=\frac{3\ln3}2-2$. There is $n_\alpha$ such that for all $n\ge n_\alpha$ there are $c,D>0$ such that running Algorithm 3 (threshold $\alpha$) on $n$ agents with XOS valuations, normal-form APS-partitions of entitlement $1/n$ and small items gives, with probability at least $1-1/n$: for every agent $i$ and iteration $k\in[n]$, $i\in A_k$ implies $\beta^k_i\ge\alpha+(\alpha^*-\alpha)/2$.
--
--   Differences from the source:
--   - reading: APS-partitions satisfying Lemma A.2 → also small items v_i(e) < α; reason: standing assumption of Appendices B–C ('we will also assume that these APS partitions satisfy Claim A.1', p. 33)
--   - reading: there exist values of c, D > 0 → ∃ c, D > 0 depending only on n, chosen before the instance; reason: the paper chooses c, D as functions of n (pp. 49, 52)
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
--   - encoding: with probability at least 1 − 1/n → the PMF of the trajectory gives the event outer measure ≥ ENNReal.ofReal(1 − 1/n); reason: Lean convention for probabilities in [0, ∞]
--   - encoding: running Algorithm 3 (ties in the sort, Lemma A.3 sub-bundles and Algorithm 4's sort order unspecified) → the bound holds for every resolution of these choices meeting AChoices.Valid; a failed step (β below the threshold) gives the picked agent ∅; reason: the paper's algorithm leaves the choices open; covering all of them is its 'for every run', and an agent with ∅ fails the success event as in the paper
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem B.2, p. 40

import Mathlib
import Definitions.hex_38.hex_3f.Def_MmsApsXos_Algorithm3

namespace MmsApsXos

/-- **Theorem B.2** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem B.2,
p. 40). Let `α ∈ (1/4, α*)`, `α*` as in Theorem B.1. There is `n_α` such that for all `n ≥ n_α`
there are values `c, D > 0` such that if Algorithm 3 is run on `n` agents with APS-partitions
satisfying Lemma A.2, with probability at least `1 − 1/n`, for every agent `i` and every
iteration `k ∈ [n]`, `i ∈ A_k` implies `β^k_i ≥ α + (α* − α)/2`.

**Formalization Note.** Standing assumptions of Appendix B (XOS, normal form with entitlement
`1/n`, small items `v_i(e) < α`); Algorithm 3 runs at threshold `α`. `c, D` depend only on `n`.
Trajectory index `k : Fin (n+1)` is the state at the beginning of iteration `k + 1`; at index
`n` no agent is active. The bound holds for every valid resolution of the open choices. -/
theorem theorem_B_2 (αs : ℝ)
    (hαs : (12 * αs - 3) * Real.log (3 * αs) / (1 - 3 * αs) = 3 * Real.log 3 / 2 - 2)
    (α : ℝ) (hα : 1 / 4 < α) (hααs : α < αs) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i, IsNormalAPSPartition Finset.univ (v i) (1 / (n : ℝ)) (lam i)) →
        (∀ i, SmallItems Finset.univ (v i) α) →
        ∀ ch : AChoices n m, ch.Valid v lam α →
          ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
            (alg3Law v lam α c D ch).toOuterMeasure
              {ω | ∀ k : Fin (n + 1), ∀ i ∈ (ω k).active,
                α + (αs - α) / 2 ≤ (ω k).beta v lam i} := by sorry

end MmsApsXos
