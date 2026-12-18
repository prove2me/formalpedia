-- Prove2me | Theorems.hex_2d.hex_be.Thm_ShapleyFair_theorem_4_6
-- name    : ShapleyFair.theorem_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:40.587775+00:00
-- url     : https://prove2.me/theorems/2dbe81ce-32ca-57af-b351-e3b1e40bd141
-- title:
--   Theorem 4.6 — exact ratio bounds and the harmonic hard family
-- statement:
--   For every nonnegative linear instance whose nonzero-denominator value ratios are bounded by $\gamma\ge1$, the Section 4 algorithm's allocation is feasible and $(\ln\gamma+1)$-SVF; the algorithm takes polynomially many unit-cost steps. For every integer $1\le\gamma\le n$, the paper's single-item instance has ratio exactly $\gamma$ and forces $\alpha\ge H_{\gamma-1}/2$.
--
--   Differences from the source:
--   - reading: O(ln γ) and asymptotic tightness → the proof's constants ln γ + 1 and H_(γ−1)/2 on its explicit family; reason: these are the quantitative bounds proved on pp. 19-20.
--   - generalization: γ is the least maximum ratio → any supplied γ ≥ 1 bounding all ratios is allowed; reason: choosing the source maximum specializes Lean to the paper.
--   - generalization: there exists a polynomial-time algorithm computing a (ln γ + 1)-SVF allocation → the specific allocation linearAlgAllocation (agent i gets ϕ_i(e)/(v_i(e)·α_e) of item e, α_e = Σ_{j: v_j(e) ≠ 0} ϕ_j(e)/v_j(e), the p. 19 algorithm applied item by item via Observation 4.4) is feasible and (ln γ + 1)-SVF; reason: a specific algorithm with the guarantee witnesses the existence claim; its per-item ratio α_e is the least single-item SVF factor (pp. 18-20), so it meets every bound the paper proves.
--   - reading: polynomial-time algorithm, with no machine model → linearAlgCost n m = m(n² + 8n + 2) unit-cost real-arithmetic steps (sorting, the Corollary 4.3 recursion, α_e, the bundles), bounded by c(n + m + 1)^d; reason: the paper counts these steps on p. 16 (O(n) per item after sorting, O(mn) overall); unit-cost real arithmetic is the only model in which its real-valued inputs make sense.
-- source:
--   arXiv:2606.16743v1, Theorem 4.6, pp. 19-20

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel

noncomputable section

namespace ShapleyFair

/-- Theorem 4.6: the Section 4 algorithm's allocation is feasible and `(ln γ + 1)`-SVF, it runs in
polynomially many unit-cost steps (`linearAlgCost`), and the `H_(γ-1)/2` lower family. -/
theorem theorem_4_6 :
    (∀ {n m : ℕ}, 0 < n → ∀ a : Fin n → Fin m → ℝ,
      (∀ i e, 0 ≤ a i e) → ∀ γ : ℝ, RatioBound a γ →
      Feasible (linearAlgAllocation a) ∧
        IsSVF (linearInstance a) (Real.log γ + 1) (linearAlgAllocation a)) ∧
    (∃ c d : ℕ, ∀ n m : ℕ, linearAlgCost n m ≤ c * (n + m + 1) ^ d) ∧
    (∀ n g : ℕ, 1 ≤ g → g ≤ n →
      let a : Fin n → Fin 1 → ℝ := fun i _ => gammaHardValue g i
      RatioBound a g ∧
        (∃ i j : Fin n, a j 0 ≠ 0 ∧ a i 0 = (g : ℝ) * a j 0) ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF (gammaHardInstance g n) α x →
            harmonicReal (g - 1) / 2 ≤ α) := by sorry

end ShapleyFair
