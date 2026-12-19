-- Prove2me | Theorems.hex_02.hex_4e.Thm_ChoresWMMS_gap_lp_small_rational_solution
-- name    : ChoresWMMS.gap_lp_small_rational_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:26:53.643745+00:00
-- url     : https://prove2.me/theorems/024e5c18-b652-539e-b5a8-10600a905768
-- title:
--   Feasible App. A.2 LP has a rational solution with entries of size $\le (nm)!\,(B^{nm+2})^{nm}$
-- statement:
--   The assignment LP of Appendix A.2 has a rational solution of polynomially bounded bit size whenever it is feasible.
--
--   Let $n,m\ge0$, $B\ge1$, and let the costs $v_i(e_j)$ and thresholds $T_i$ be rationals whose numerators (in absolute value) and denominators are at most $B$. Suppose the system
--   $$
--   x_{ij}\ge0,\qquad\sum_i x_{ij}=1,\qquad x_{ij}>0\Rightarrow v_i(e_j)\le T_i,\qquad\sum_j v_i(e_j)x_{ij}\le T_i
--   $$
--   has a real solution. Then it has a rational solution $x$ such that, with $k=nm$, every entry satisfies
--   $$
--   |\mathrm{num}(x_{ij})|,\ \mathrm{den}(x_{ij})\ \le\ k!\,\big(B^{k+2}\big)^{k}.
--   $$
--
--   The bit length of the bound is $O\big(k\log k+k^2\log B\big)$, polynomial in the input size. Appendix A.2 asks for a basic feasible solution of this program in polynomial time; this lemma certifies that some solution has polynomially many bits. That is what the LP-solving step `gap_lp_solve_polytime` has to output. It strengthens [gap_lp_rational_solution](p2m:theorem/79c159b8-1765-545e-9e48-70f35b38e6aa).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30): 'we can find a basic feasible solution to this program ... in polynomial time'.

import Mathlib

namespace ChoresWMMS

theorem gap_lp_small_rational_solution {n m : ℕ} (v : Fin n → Fin m → ℚ) (T : Fin n → ℚ) (B : ℕ) (hB1 : 1 ≤ B)
    (hv : ∀ i j, (v i j).num.natAbs ≤ B ∧ (v i j).den ≤ B)
    (hT : ∀ i, (T i).num.natAbs ≤ B ∧ (T i).den ≤ B)
    (hfeas : ∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → (v i j : ℝ) ≤ T i) ∧ (∀ i, ∑ j, (v i j : ℝ) * x i j ≤ T i)) :
    ∃ x : Fin n → Fin m → ℚ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → v i j ≤ T i) ∧ (∀ i, ∑ j, v i j * x i j ≤ T i) ∧
      (∀ i j, (x i j).num.natAbs ≤ (n * m).factorial * (B ^ (n * m + 2)) ^ (n * m) ∧
        (x i j).den ≤ (n * m).factorial * (B ^ (n * m + 2)) ^ (n * m)) := by sorry

end ChoresWMMS
