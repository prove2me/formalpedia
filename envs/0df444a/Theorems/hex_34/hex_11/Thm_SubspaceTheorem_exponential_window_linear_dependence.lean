-- Prove2me | Theorems.hex_34.hex_11.Thm_SubspaceTheorem_exponential_window_linear_dependence
-- name    : SubspaceTheorem.exponential_window_linear_dependence
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T11:39:44.552022+00:00
-- url     : https://prove2.me/theorems/34111243-209c-4c2b-9b76-3876a8023d13
-- title:
--   n-Dimensional S-Adic Exponential-Window Gap Principle
-- statement:
--   Let $n \ge 1$, let $S$ be a finite set of primes, and let $L_{\infty} \in M_n(\mathbb{R})$ and $L_p \in M_n(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices ($\det = 1$). Let $e_{i,\infty}, e_{i,p} \in \mathbb{R}$ be weights satisfying $\sum_{i=1}^n e_{i,\infty} + \sum_{p \in S} \sum_{i=1}^n e_{i,p} \le -\eta$ for some $\eta > 0$, and put $E = \sum_i |e_{i,\infty}| + \sum_{p \in S} \sum_i |e_{i,p}|$ and $\varepsilon = \frac{\eta}{2(1 + E)}$. If $Q \ge 2$ satisfies $n! < Q^{\eta/2}$, then any $n$ integer vectors $\mathbf{x}_1, \dots, \mathbf{x}_n \in \mathbb{Z}^n$ in the exponential window $Q \le \|\mathbf{x}_k\|_\infty \le Q^{1+\varepsilon}$ that satisfy the simultaneous linear-form bounds
--
--   $$
--   |L_{i,\infty}(\mathbf{x}_k)| \le \|\mathbf{x}_k\|_\infty^{e_{i,\infty}}, \qquad |L_{i,p}(\mathbf{x}_k)|_p \le \|\mathbf{x}_k\|_\infty^{e_{i,p}}
--   $$
--
--   are linearly dependent over $\mathbb{Q}$, i.e., $\det([\mathbf{x}_1, \dots, \mathbf{x}_n]) = 0$.
--
--   This is the $n$-dimensional $S$-adic Gap Principle: because $|D|_\infty \prod_{p \in S} |D|_p \ge 1$ for every nonzero integer $D \in \mathbb{Z} \setminus \{0\}$, whereas unimodularity forces the archimedean and $p$-adic determinant norms to multiply to at most $n! \, Q^{-\eta/2} < 1$, all qualifying vectors within a single exponential height interval $[Q, Q^{1+\varepsilon}]$ must lie in a common proper rational subspace.
--
--   **Formalization Note** The matrix columns are `(fun i j : Fin n => (x j i : ℚ))` and its determinant vanishes over `ℚ`. Both `e_inf` and `e_p` are generalized to real-valued weights.
-- source:
--   E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge University Press, 2006, Chapter 7 (§7.5, Gap Principle); W. M. Schmidt, Diophantine Approximation, Springer, 1980, Chapter VI.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SubspaceTheorem

theorem exponential_window_linear_dependence
    (n : ℕ) (hn : 1 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℝ) (e_p : ℕ → Fin n → ℝ)
    (η : ℝ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (Q : ℕ) (hQ2 : 2 ≤ Q)
    (hQ_gap : (Nat.factorial n : ℝ) < (Q : ℝ) ^ (η / 2))
    (x : Fin n → Fin n → ℤ)
    (hx_lo : ∀ k : Fin n, (Q : ℝ) ≤ ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ))
    (hx_hi : ∀ k : Fin n, ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ) ≤
      (Q : ℝ) ^ (1 + η / (2 * (1 + ((∑ i : Fin n, |e_inf i|) + ∑ p ∈ S, ∑ i : Fin n, |e_p p i|)))))
    (hx_inf : ∀ k i : Fin n, |L_inf.mulVec (fun j => (x k j : ℝ)) i| ≤
      ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ) ^ (e_inf i))
    (hx_p : ∀ k : Fin n, ∀ (p : ℕ) (hp : p ∈ S),
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ i : Fin n, ‖(L_p p).mulVec (fun j => (x k j : ℚ_[p])) i‖ ≤
        ((Finset.univ.sup (fun j => (x k j).natAbs) : ℕ) : ℝ) ^ (e_p p i)) :
    Matrix.det (fun i j : Fin n => (x j i : ℚ)) = 0 := by
  sorry

end SubspaceTheorem
