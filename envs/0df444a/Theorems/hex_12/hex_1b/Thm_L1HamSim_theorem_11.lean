-- Prove2me | Theorems.hex_12.hex_1b.Thm_L1HamSim_theorem_11
-- name    : L1HamSim.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:48:33.765602+00:00
-- url     : https://prove2.me/theorems/121b07bf-f362-5d5a-a865-12263b5ad6ec
-- title:
--   Theorem 11 (averaging, spectral norm): $\|E(t,0)-e^{-itH_{\mathrm{av}}}\|_\infty\le2\|H\|_{\infty,1}^2$
-- statement:
--   Let $t>0$ and let $H(\tau)$, $0\le\tau\le t$, be a Hermitian-valued time-dependent Hamiltonian that is continuous and nonzero everywhere on $[0,t]$. Let $E(t,0)=\exp_{\mathcal T}(-i\int_0^tH)$, $H_{\mathrm{av}}=\frac1t\int_0^tH(\tau)d\tau$ and $E_{\mathrm{av}}(t)=e^{-itH_{\mathrm{av}}}$. Then
--   $$\|E(t,0)-E_{\mathrm{av}}(t)\|_\infty\le2\|H\|_{\infty,1}^2,$$
--   with $\|\cdot\|_\infty$ the spectral norm and $\|H\|_{\infty,1}=\int_0^t\|H(\tau)\|_\infty d\tau$.
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: E(t,0) = expT(−i∫_0^t dτ H(τ)), the solution of the Schrödinger equation (3), with channel ℰ(t,0)(ρ) = E(t,0)ρE†(t,0) → evol H t 0 = the value at t of the continuous solution of the integral equation (5), E(τ) = I − i∫_0^τ H(σ)E(σ)dσ; evolChannel H t 0 ρ = E ρ E†; reason: the paper states that E(t,0) satisfies (5) equivalently (p. 5); for H integrable on [0,t] the solution of (5) exists and is unique, and (5) also covers the finitely many discontinuities allowed in Section 3, where no derivative exists
--   - encoding: H(τ) a time-dependent Hamiltonian defined for 0 ≤ τ ≤ t → H : ℝ → Mat n with H τ Hermitian for τ ∈ [0,t]; values outside [0,t] are never used; reason: a Hamiltonian is a Hermitian operator; every quantity of the statement depends only on H on [0,t]
--   - encoding: t unconstrained, H_av := (1/t)∫_0^t dτ H(τ) → 0 < t, avgHam H t = t⁻¹ • ∫ τ in 0..t, H τ; reason: H_av is undefined at t = 0; at t > 0 this is the printed definition
--   - encoding: E_av(t) := e^{−itH_av} and its channel ℰ_av(t)(ρ) = E_av(t)ρE_av(t)† → NormedSpace.exp (−(i·t) • avgHam H t), adMap of it; reason: same matrix exponential and the same channel
--   - encoding: ‖H‖_{∞,1} = ∫_0^t dτ ‖H(τ)‖_∞, spectral norm ‖·‖_∞ (Eqs. (10)-(11)) → ∫ τ in 0..t, specNorm (H τ), specNorm = operator norm on Euclidean ℂ^n (Mathlib L2Operator norm); reason: same quantity; the integrand is integrable under the hypotheses
-- source:
--   arXiv:1906.07115v2, Theorem 11, p. 39

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

/-- Theorem 11 (Hamiltonian simulation by averaging (spectral-norm distance)),
arXiv:1906.07115v2, p. 39, Eq. (163). Let `t > 0` and let `H(τ)`, `0 ≤ τ ≤ t`, be Hermitian,
continuous and nonzero everywhere; `H_av = (1/t) ∫_0^t H` and `E_av(t) = e^{−itH_av}`. Then
`‖E(t, 0) − E_av(t)‖_∞ ≤ 2 ‖H‖_{∞,1}²` (spectral norm), `‖H‖_{∞,1} = ∫_0^t ‖H(τ)‖_∞ dτ`. -/
theorem theorem_11 {n : ℕ} (H : ℝ → Mat n) (t : ℝ) (ht : 0 < t)
    (hcont : ContinuousOn H (Set.Icc 0 t))
    (hHerm : ∀ τ ∈ Set.Icc 0 t, (H τ).IsHermitian)
    (hne : ∀ τ ∈ Set.Icc 0 t, H τ ≠ 0) :
    specNorm (evol H t 0 - NormedSpace.exp (-(Complex.I * (t : ℂ)) • avgHam H t)) ≤
      2 * (∫ τ in (0 : ℝ)..t, specNorm (H τ)) ^ 2 := by sorry

end L1HamSim
