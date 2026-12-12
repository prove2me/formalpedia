-- Prove2me | Theorems.hex_04.hex_25.Thm_SubspaceTheorem_compound_lattice_penultimate_gap
-- name    : SubspaceTheorem.compound_lattice_penultimate_gap
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-28T15:12:45.326826+00:00
-- url     : https://prove2.me/theorems/04259a3d-6139-5225-9e4a-5810b76aea53
-- title:
--   S-Adic Compound Lattice Lift and Penultimate Successive-Minima Gap
-- statement:
--   Let $n \ge 2$, $1 \le k < n$, $r = n - k$, and $N = \binom{n}{r}$, and let $L_\infty \in M_n(\mathbb{R})$ and $L_p \in M_n(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices with weights $\tilde{e}_i \in \mathbb{R}$ and $e_{i,p} \in \mathbb{Q}$ satisfying the global balance $\sum_{i=0}^{n-1} \tilde{e}_i + \sum_{p \in S} \sum_{i=0}^{n-1} e_{i,p} = 0$. Fix constants $C_0, c_1, \delta_1 > 0$.
--
--   Define the compound weights $E_{I,\infty} = \sum_{t \in I} \tilde{e}_t$ and $E_{I,p} = \sum_{t \in I} e_{t,p}$ for $r$-subsets $I$. Then $\sum_I E_{I,\infty} + \sum_{p \in S} \sum_I E_{I,p} = 0$, and there exist $Q_{\mathrm{sep}} \ge 2$ and $C'_0, c'_1 > 0$ such that for every $Q \ge Q_{\mathrm{sep}}$ and every linearly independent $S$-adic lattice basis $\mathbf{v}_0, \dots, \mathbf{v}_{n-1} \in \mathbb{Z}[1/S]^n$ with gauges $0 < \lambda_0 \le \dots \le \lambda_{n-1}$, $\prod_j \lambda_j \le C_0$, and gap $\lambda_k / \lambda_{k-1} \ge c_1 Q^{\delta_1}$, there exist a linearly independent $S$-adic compound family $\mathbf{w}_0, \dots, \mathbf{w}_{N-1} \in \mathbb{Z}[1/S]^N$ and monotone bounds $0 < \mu_0 \le \dots \le \mu_{N-1}$ satisfying:
--
--   $$\prod_{j=0}^{N-1} \mu_j \le C'_0, \qquad \frac{\mu_{N-1}}{\mu_{N-2}} \ge c'_1 Q^{\delta_1}, \qquad \operatorname{span}_{\mathbb{Q}}\{\mathbf{w}_0, \dots, \mathbf{w}_{N-2}\} = H^{(r)}(\mathbf{v}),$$
--
--   together with the $S$-adic compound inequalities $|(L_\infty^{(r)} \mathbf{w}_j)_I| \le \mu_j Q^{E_{I,\infty}}$ and $\|(L_p^{(r)} \mathbf{w}_j)_I\|_p \le Q^{E_{I,p}}$ for all $p \in S$.
--
--   This transfers any rank-$k$ Davenport gap in dimension $n$ to a penultimate gap in dimension $N = \binom{n}{r}$, isolating the Plücker hyperplane $H^{(r)}(\mathbf{v})$ as the span of the first $N-1$ compound vectors.
--
--   **Formalization Note** Compound weights and compound matrices use `compoundWeightReal`, `compoundWeightRat`, `compoundMatrixFin`, and `compoundHyperplaneFin` from `Definitions.Def_SubspaceTheorem_compound_lattice`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Springer, 1980, Chapter VI (§§4–5); E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge, 2006, Chapter 7 (§7.3).

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

set_option autoImplicit false

namespace SubspaceTheorem

theorem compound_lattice_penultimate_gap
    (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_tilde : Fin n → ℝ) (e_p : ℕ → Fin n → ℚ)
    (htilde_sum : (∑ i : Fin n, e_tilde i) + (∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ)) = 0)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    let E_inf : Fin N → ℝ := compoundWeightReal e_tilde
    let E_p : ℕ → Fin N → ℚ := fun p => compoundWeightRat (e_p p)
    ((∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0) ∧
    ∃ (hN : 2 ≤ N) (Q_sep : ℕ) (C0' c1' : ℝ),
      2 ≤ Q_sep ∧ 0 < C0' ∧ 0 < c1' ∧
      ∀ (Q : ℕ), Q_sep ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
        LinearIndependent ℚ v →
        (∀ j : Fin n, 0 < lam j) →
        Monotone lam →
        (∏ j : Fin n, lam j ≤ C0) →
        (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
        (∀ j : Fin n, IsSIntVec S (v j)) →
        (∀ j i : Fin n, |L_inf.mulVec (fun s => (v j s : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin n, ‖(L_p p).mulVec (fun s => (v j s : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        ∃ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
          LinearIndependent ℚ w ∧
          (∀ j : Fin N, 0 < μ j) ∧
          Monotone μ ∧
          (∏ j : Fin N, μ j ≤ C0') ∧
          (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) ∧
          (∀ j : Fin N, IsSIntVec S (w j)) ∧
          (∀ j i : Fin N, |(compoundMatrixFin (r := r) L_inf).mulVec (fun s => (w j s : ℝ)) i| ≤
            μ j * (Q : ℝ) ^ (E_inf i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin N, ‖(compoundMatrixFin (r := r) (L_p p)).mulVec (fun s => (w j s : ℚ_[p])) i‖ ≤
              (Q : ℝ) ^ (E_p p i : ℝ)) ∧
          Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) = compoundHyperplaneFin hkn v := by
  sorry

end SubspaceTheorem
