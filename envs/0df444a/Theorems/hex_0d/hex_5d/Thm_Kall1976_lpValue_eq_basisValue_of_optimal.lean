-- Prove2me | Theorems.hex_0d.hex_5d.Thm_Kall1976_lpValue_eq_basisValue_of_optimal
-- name    : Kall1976.lpValue_eq_basisValue_of_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:31:24.375024+00:00
-- url     : https://prove2.me/theorems/0d5dd72c-0afd-59c5-9a57-9810fb4d5877
-- title:
--   The LP value equals $c_B^\top B^{-1}b$ at an optimal feasible basis
-- statement:
--   Let $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$, $c\in\mathbb R^n$, and let $\gamma=\inf\{c^\top x: Ax=b,\ x\ge0\}\in[-\infty,+\infty]$ be the extended-real optimal value of the standard-form linear program. Let $\tau:\{1,\dots,m\}\to\{1,\dots,n\}$ select $m$ columns with basis matrix $B=(a_{\tau(1)},\dots,a_{\tau(m)})$ and basic costs $c_B=(c_{\tau(1)},\dots,c_{\tau(m)})$. If
--
--   1. $\det B\neq0$,
--   2. $B^{-1}b\ge 0$ (primal feasibility of the basic solution), and
--   3. $c^\top-c_B^\top B^{-1}A\ge0$ (nonnegative reduced costs),
--
--   then the optimal value is finite and equals the basis value:
--   $$
--   \gamma=c_B^\top B^{-1}b .
--   $$
--
--   This is the optimality criterion behind Kall's basis value $\gamma_i(t)=c_B(t)^\top B_i(t)^{-1}b(t)$ on the basis region of the $i$-th basis.
--
--   **Formalization Note** The optimal value is `KallMayer.Recourse.LPValue A c b`, an `EReal` infimum; the basis matrix is `A.submatrix id τ` with Mathlib's nonsingular inverse.
-- source:
--   Kall, Stochastic Linear Programming, Springer 1976, Chapter II §1, definition of the basis value γ_i and the optimal basis regions in Theorem 8 (printed p. 29 / PDF35); standard simplex optimality criterion (e.g. Dantzig, Linear Programming and Extensions, 1963).

import Definitions.hex_62.hex_77.Def_KallMayer_Recourse_LPValue

open Matrix

namespace Kall1976

theorem lpValue_eq_basisValue_of_optimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (τ : Fin m → Fin n)
    (hdet : (A.submatrix id τ).det ≠ 0)
    (hprimal : ∀ i, 0 ≤ Matrix.mulVec (A.submatrix id τ)⁻¹ b i)
    (hdual : ∀ j, 0 ≤ c j - ∑ k, c (τ k) * ((A.submatrix id τ)⁻¹ * A) k j) :
    KallMayer.Recourse.LPValue A c b =
      ((dotProduct (fun k => c (τ k)) (Matrix.mulVec (A.submatrix id τ)⁻¹ b) : ℝ) : EReal) := by sorry

end Kall1976
