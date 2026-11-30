-- Prove2me | Theorems.hex_2d.hex_d7.Thm_AgnosticTNS_Aux_U36_agnostic_bookkeeping
-- name    : AgnosticTNS.Aux.U36.agnostic_bookkeeping
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:47:05.308302+00:00
-- url     : https://prove2.me/theorems/2dd75a84-5440-5c87-9608-895359aa3e5c
-- title:
--   Union bound, Eq. (3.59) and $\vartheta=\epsilon$ substitution (proofs of Theorem 3.6 / Corollary 3.7)
-- statement:
--   These are the elementary steps in the proofs of Theorem 3.6 and Corollary 3.7 of Caro–McHugh–Strelchuk that turn the per-call guarantees into the stated bounds.
--
--   Let $\rho$ be a positive semidefinite matrix and $\psi$ any vector. Let $\mathrm{OPT},\epsilon,\vartheta,\delta,r$ be reals with $\delta\ge0$, and let $L\in\mathbb N$.
--
--   1. **Union bound.** Algorithm 1 makes at most $L$ disentangling tomography calls and one final residual call, each with failure probability $\delta/(2L+2)$. The total failure probability is at most
--   $$
--   (L+1)\cdot\frac{\delta}{2L+2}\le\delta.
--   $$
--   2. **No overlap promise (Eq. (3.59)).** If $\mathrm{OPT}<\epsilon$, every vector satisfies
--   $$
--   \langle\psi|\rho|\psi\rangle\ \ge\ 0\ >\ \mathrm{OPT}-\epsilon.
--   $$
--   In particular, the default output already meets the additive-error guarantee.
--   3. **Substituting $\vartheta=\epsilon$.** If $\vartheta=\epsilon>0$, then $\vartheta\,\min\{\epsilon,\vartheta\}^4=\epsilon^5$. This turns the denominator of (3.54) into that of (3.58).
--   4. **Absorbing the final residual call.** If $\epsilon,\vartheta\in(0,1]$, $L\ge1$ and $r\ge1$, the factor $1/(\vartheta(\epsilon/8)^2)$ of the residual call (accuracy $\epsilon/8$) is dominated by the main factor of (3.54):
--   $$
--   \frac{64}{\vartheta\,\epsilon^{2}}\ \le\ \frac{64\,L^{5}r^{2}}{\vartheta\,\min\{\epsilon,\vartheta\}^{4}}.
--   $$
--
--   **Formalization Note** $\langle\psi|\rho|\psi\rangle$ is the real part of `star ψ ⬝ᵥ (ρ *ᵥ ψ)`. Here $r$ plays the role of $r_{\max}$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Theorem 3.6 (union bound δ/(2L+2), final call absorbed into (3.54)), p.23, and proof of Corollary 3.7, Eqs. (3.54), (3.58), (3.59), pp.23-24

import Mathlib
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.U36

theorem agnostic_bookkeeping {N : Type} [Fintype N] (ρ : Matrix N N ℂ) (hρ : ρ.PosSemidef) (ψ : N → ℂ)
    (OPT ε ϑ δ r : ℝ) (L : ℕ) (hδ : 0 ≤ δ) :
    ((L : ℝ) + 1) * (δ / (2 * (L : ℝ) + 2)) ≤ δ ∧
    (OPT < ε → OPT - ε < (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re) ∧
    (0 < ε → ϑ = ε → ϑ * (min ε ϑ) ^ 4 = ε ^ 5) ∧
    (0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 → 1 ≤ L → 1 ≤ r →
      64 / (ϑ * ε ^ 2) ≤ 64 * (L : ℝ) ^ 5 * r ^ 2 / (ϑ * (min ε ϑ) ^ 4)) := by sorry

end AgnosticTNS.Aux.U36
