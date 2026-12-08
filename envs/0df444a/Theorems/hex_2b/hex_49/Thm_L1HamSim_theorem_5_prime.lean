-- Prove2me | Theorems.hex_2b.hex_49.Thm_L1HamSim_theorem_5_prime
-- name    : L1HamSim.theorem_5_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:01.525799+00:00
-- url     : https://prove2.me/theorems/2b495265-9f0d-54ff-b0e8-b8cd6fc605bf
-- title:
--   Theorem 5′ (continuous qDRIFT (LC), short time): $\|\mathcal E(t,0)-\mathcal U(t,0)\|_\diamond\le4\|H\|_{\infty,1,1}^2$
-- statement:
--   Let $t>0$ and $H(\tau)=\sum_{l=1}^LH_l(\tau)$, $0\le\tau\le t$, nonzero everywhere, where each $H_l$ is Hermitian-valued, continuous and nonzero everywhere on $[0,t]$. Let $\mathcal E(t,0)(\rho)=E(t,0)\rho E(t,0)^\dagger$ with $E(t,0)=\exp_{\mathcal T}(-i\int_0^tH)$ and let $\mathcal U(t,0)$ be the LC continuous qDRIFT channel (86)
--   $$\mathcal U(t,0)(\rho)=\sum_{l=1}^L\int_0^td\tau\,p_l(\tau)e^{-iH_l(\tau)/p_l(\tau)}\rho\,e^{iH_l(\tau)/p_l(\tau)},\qquad p_l(\tau)=\|H_l(\tau)\|_\infty/\|H\|_{\infty,1,1}.$$
--   Then $\|\mathcal E(t,0)-\mathcal U(t,0)\|_\diamond\le4\|H\|_{\infty,1,1}^2$, with $\|H\|_{\infty,1,1}=\int_0^t\sum_l\|H_l(\tau)\|_\infty d\tau$ and the unhalved diamond norm (17).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: E(t,0) = expT(−i∫_0^t dτ H(τ)), the solution of the Schrödinger equation (3), with channel ℰ(t,0)(ρ) = E(t,0)ρE†(t,0) → evol H t 0 = the value at t of the continuous solution of the integral equation (5), E(τ) = I − i∫_0^τ H(σ)E(σ)dσ; evolChannel H t 0 ρ = E ρ E†; reason: the paper states that E(t,0) satisfies (5) equivalently (p. 5); for H integrable on [0,t] the solution of (5) exists and is unique, and (5) also covers the finitely many discontinuities allowed in Section 3, where no derivative exists
--   - encoding: H(τ) = Σ_{l=1}^L H_l(τ) defined for 0 ≤ τ ≤ t, each H_l Hermitian-valued (LC model, Eq. (21)) → Hs : Fin L → ℝ → Mat n, H = fun τ => Σ_l Hs l τ, each Hs l τ Hermitian for τ ∈ [0,t]; reason: same family; values outside [0,t] are never used; L ≥ 1 and n ≥ 1 follow from 'H nonzero everywhere' with t > 0
--   - reading: t unconstrained ('defined for 0 ≤ τ ≤ t') → 0 < t; reason: at t = 0, ‖H‖_{∞,1} = 0, p(τ) = 0/0 is undefined, and an integral over [0,0] makes the qDRIFT channel the zero map, so the printed bound would compare the identity channel with 0; 'p(τ) is a probability density' (p. 14) presupposes a nondegenerate interval
--   - encoding: ‖H‖_{∞,1,1} = ∫_0^t dτ Σ_l ‖H_l(τ)‖_∞ (Section 2.2) → ∫ τ in 0..t, Σ_l specNorm (Hs l τ); reason: same quantity; the integrand is continuous on [0,t]
--   - encoding: ‖ℰ‖_⋄ = max{‖(ℰ ⊗ 1_H)(B)‖₁ : ‖B‖₁ ≤ 1}, B on H ⊗ H (Eq. (17)) → published RandomDimReduction.Channel.diamond of the difference map: reference of the input dimension on the left, unhalved trace norm, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation of B and of the output and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand side is nonnegative
-- source:
--   arXiv:1906.07115v2, Theorem 5′, p. 21

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

open MeasureTheory

/-- Theorem 5′ (L1-norm error bound for continuous qDRIFT (LC), short-time version),
arXiv:1906.07115v2, p. 21, Eq. (87). Let `t > 0`, `H(τ) = Σ_{l=1}^L H_l(τ)`, `0 ≤ τ ≤ t`, nonzero
everywhere, each `H_l` Hermitian, continuous and nonzero everywhere. With the LC continuous qDRIFT
channel `U(t, 0)` of Eq. (86) (`p_l(τ) = ‖H_l(τ)‖_∞ / ‖H‖_{∞,1,1}`),
`‖ℰ(t, 0) − U(t, 0)‖_⋄ ≤ 4 ‖H‖_{∞,1,1}²`, `‖H‖_{∞,1,1} = ∫_0^t Σ_l ‖H_l(τ)‖_∞ dτ`. -/
theorem theorem_5_prime {n L : ℕ} (Hs : Fin L → ℝ → Mat n) (t : ℝ) (ht : 0 < t)
    (hcont : ∀ l, ContinuousOn (Hs l) (Set.Icc 0 t))
    (hHerm : ∀ l, ∀ τ ∈ Set.Icc 0 t, (Hs l τ).IsHermitian)
    (hne : ∀ l, ∀ τ ∈ Set.Icc 0 t, Hs l τ ≠ 0)
    (hHne : ∀ τ ∈ Set.Icc 0 t, ∑ l, Hs l τ ≠ 0) :
    RandomDimReduction.Channel.diamond
        (fun ρ => evolChannel (fun τ => ∑ l, Hs l τ) t 0 ρ - lcChannel Hs t 0 ρ) ≤
      ENNReal.ofReal (4 * (∫ τ in (0 : ℝ)..t, ∑ l, specNorm (Hs l τ)) ^ 2) := by sorry

end L1HamSim
