-- Prove2me | Theorems.hex_11.hex_38.Thm_RandomizedPF_theorem_1
-- name    : RandomizedPF.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:15.979703+00:00
-- url     : https://prove2.me/theorems/113838c8-5e79-5fe0-84e2-a52df4aec457
-- title:
--   Theorem 1 (randomized first-order error bound)
-- statement:
--   Let $H_1,\dots,H_L$ be Hermitian $n\times n$ matrices, $t\in\mathbb R$, $V(-it)=\exp(-it\sum_jH_j)$, $S_1(\lambda)=\prod_{j=1}^L\exp(\lambda H_j)$, $S_1^{\mathrm{rev}}(\lambda)=\prod_{j=L}^1\exp(\lambda H_j)$, $r$ a positive integer and $\Lambda=\max_j\|H_j\|$. With $\mathcal V,\mathcal S_1,\mathcal S_1^{\mathrm{rev}}$ the channels of these unitaries,
--   $$\Bigl\|\mathcal V(-it)-\Bigl(\tfrac12\bigl(\mathcal S_1(-it/r)+\mathcal S_1^{\mathrm{rev}}(-it/r)\bigr)\Bigr)^r\Bigr\|_\diamond\le\frac{(\Lambda|t|L)^4}{r^3}\exp\Bigl(\frac{2\Lambda|t|L}{r}\Bigr)+\frac{2(\Lambda|t|L)^3}{3r^2}\exp\Bigl(\frac{\Lambda|t|L}{r}\Bigr),$$
--   where the $r$-th power is $r$-fold composition (fresh randomness in each segment).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - reading: Λ := max_j ‖H_j‖ (spectral norm) → maxNorm H = ⨆ j : Fin L, specNorm (H j); reason: equals the maximum for L ≥ 1; for L = 0 the maximum is undefined and the supremum is 0 (standing convention), where every operator in the statement is the identity and both sides vanish
--   - encoding: ordered products of exponentials exp(cλH_j) → Formula = list of factors (c, j), evaluated as List.prod of NormedSpace.exp ((c λ) • H j) in list order; S(cλ) = weights scaled by c; reason: same products in the printed left-to-right order
--   - encoding: the channel associated with a unitary U → unitaryChannel U : ρ ↦ U ρ U† (ℂ-linear map); reason: same map
--   - encoding: ‖E‖_⋄ = max{‖(E ⊗ 1_H)(Y)‖₁ : ‖Y‖₁ ≤ 1} (14) → published RandomDimReduction.Channel.diamond of the map: reference on the left, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand sides are nonnegative
--   - encoding: (1/2^r)(S₁(−it/r) + S₁ʳᵉᵛ(−it/r))^r → (½(Ad S₁(−it/r) + Ad S₁ʳᵉᵛ(−it/r)))^r, the r-th power in Module.End (r-fold composition); reason: the printed expression expands the r-th composition power of the averaged channel
-- source:
--   arXiv:1805.08385v2, Theorem 1, p. 5

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Theorem 1 (randomized first-order error bound), arXiv:1805.08385v2, pp. 5–6, Eq. (20). Let
`H_1, …, H_L` be Hermitian, `t ∈ ℝ`, `r` a positive integer, `Λ = max_j ‖H_j‖`. With
`V(−it) = exp(−it ∑_j H_j)`, `S₁(λ) = ∏_{j=1}^{L} exp(λH_j)`, `S₁ʳᵉᵛ(λ) = ∏_{j=L}^{1} exp(λH_j)` and the
channel `½(Ad S₁(−it/r) + Ad S₁ʳᵉᵛ(−it/r))` applied `r` times,
`‖Ad V(−it) − (½(Ad S₁(−it/r) + Ad S₁ʳᵉᵛ(−it/r)))^r‖_⋄ ≤ (Λ|t|L)^4/r^3 · exp(2Λ|t|L/r)
  + 2(Λ|t|L)^3/(3r^2) · exp(Λ|t|L/r)`. -/
theorem theorem_1 {n : Type} [Fintype n] [DecidableEq n] {L : ℕ}
    (H : Fin L → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian) (t : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    RandomDimReduction.Channel.diamond
        ⇑(unitaryChannel (idealEvolution H (-Complex.I * t)) -
          firstOrderChannel H (-Complex.I * t / r) ^ r) ≤
      ENNReal.ofReal
        ((maxNorm H * |t| * L) ^ 4 / (r : ℝ) ^ 3 * Real.exp (2 * maxNorm H * |t| * L / r) +
          2 * (maxNorm H * |t| * L) ^ 3 / (3 * (r : ℝ) ^ 2) * Real.exp (maxNorm H * |t| * L / r)) := by sorry

end RandomizedPF
