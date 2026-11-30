-- Prove2me | Theorems.hex_19.hex_61.Thm_NullConeNonlinearClock_sharp_seed_clock_boost_response
-- name    : NullConeNonlinearClock.sharp_seed_clock_boost_response
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T05:12:11.623817+00:00
-- url     : https://prove2.me/theorems/1961241d-3226-4f3b-adcf-2677ae834ac2
-- title:
--   Clock-projected boost response from a sharp-area seed
-- statement:
--   Let $H$ be a complex Hilbert space with orthogonal projections $P$ onto the clock window and $S$ onto the seed-area subspace. The seed $\psi$ lies in the range of $S$. Let $W$ be a unitary rephased to fix that subspace pointwise. Assume $P$ commutes with $W$ and $S$. For bounded symmetric sources $X,Y$ with $\|Y\psi\|\leq 1$, define
--   $$
--   \Delta X=WXW^{-1}-X,\qquad x=(I-S)X\psi,\qquad y=(I-S)Y\psi.
--   $$
--   Suppose $a$ is a real prediction for the imaginary commutator expectation and that
--   $$
--   \left|\operatorname{Im}\langle\psi,[Y,\Delta X]\psi\rangle-a\right|\leq e_C,
--   \qquad \|(I-P)x\|\leq b_X,
--   \qquad \|(I-P)y\|\leq b_Y.
--   $$
--   Then $\Delta X\psi=Wx-x$, the mixed amplitude satisfies $\langle Y\psi,\Delta X\psi\rangle=\langle y,\Delta X\psi\rangle$, and $P\Delta X\psi$ is orthogonal to the seed-area subspace. Its norm obeys
--   $$
--   \|P\Delta X\psi\|\geq
--   \max\{0,(|a|-e_C)/2-2b_Xb_Y\}.
--   $$
--   A strict margin certifies a nonzero clock-admitted component away from the seed area. This is a conditional estimate for the fixed-source test in the [two-source comparison](https://prove2.me/theorems/80446eb6-d62c-4fd0-8c48-af796d6d0fd3). The exact commutator error and source-tail bounds for the four-dimensional gravitational preparation remain physical inputs.
-- source:
--   Original supporting lemma for Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (4.12), (5.20), and (5.37), https://arxiv.org/html/2611.34924v1#S4.E12. Companion to the open two-source comparison on Prove2Me.

import Mathlib

open scoped InnerProductSpace

namespace NullConeNonlinearClock

/-- On a sharp-area seed, the rephased boost response and its mixed signal depend
only on components orthogonal to the seed area. Clock rejection therefore enters
the lower bound only through those components of the two source vectors. -/
theorem sharp_seed_clock_boost_response
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P S : Submodule ℂ H) [P.HasOrthogonalProjection] [S.HasOrthogonalProjection]
    (W : H ≃ₗᵢ[ℂ] H) (X Y : H →L[ℂ] H) (ψ : H)
    (sharp : ψ ∈ S) (boostFixed : ∀ v ∈ S, W v = v)
    (clockBoost : ∀ v, P.starProjection (W v) = W (P.starProjection v))
    (areaClock : ∀ v, S.starProjection (P.starProjection v) =
      P.starProjection (S.starProjection v))
    (xSymm : ∀ u v, inner ℂ (X u) v = inner ℂ u (X v))
    (ySymm : ∀ u v, inner ℂ (Y u) v = inner ℂ u (Y v))
    (yNorm : ‖Y ψ‖ ≤ 1) (leading eC bX bY : ℝ) :
    let Δ := fun v => W (X (W.symm v)) - X v
    let x := Sᗮ.starProjection (X ψ)
    let y := Sᗮ.starProjection (Y ψ)
    |(inner ℂ ψ (Y (Δ ψ) - Δ (Y ψ))).im - leading| ≤ eC →
    ‖Pᗮ.starProjection x‖ ≤ bX →
    ‖Pᗮ.starProjection y‖ ≤ bY →
    Δ ψ = W x - x ∧
      inner ℂ (Y ψ) (Δ ψ) = inner ℂ y (Δ ψ) ∧
      P.starProjection (Δ ψ) ∈ Sᗮ ∧
      max 0 ((|leading| - eC) / 2 - 2 * bX * bY) ≤ ‖P.starProjection (Δ ψ)‖ := by sorry

end NullConeNonlinearClock
