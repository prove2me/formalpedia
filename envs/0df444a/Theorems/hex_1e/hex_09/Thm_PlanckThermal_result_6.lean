-- Prove2me | Theorems.hex_1e.hex_09.Thm_PlanckThermal_result_6
-- name    : PlanckThermal.result_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:17.784721+00:00
-- url     : https://prove2.me/theorems/1e099573-2b76-55ad-9626-2a9ea0880caf
-- title:
--   Result (Eq. (6)) — Planckian bound $\tau\ge\tau_{\rm Pl}\,\chi(\bar H_S,\delta,\varepsilon)$ on a seminorm ball
-- statement:
--   Let a thermalization machine satisfy Requirement 1 (an ancilla of any finite dimension, a continuous Hermitian control on $S\otimes M$ and an initial density matrix, none depending on the system Hamiltonian) and Requirement 2: for a Hermitian $\bar H_S$, $\delta,\varepsilon\in\mathbb R$ and $\tau\ge0$,
--
--   $$
--   D\big(\rho_S(\tau,H_S),\omega(\beta,H_S)\big)\le\varepsilon\quad\text{for all }H_S\in B_\delta=\{H:\|H-\bar H_S\|\le\delta\}.
--   $$
--
--   Then, with $\tau_{\rm Pl}=\hbar\beta$,
--
--   $$
--   \tau\ge\tau_{\rm Pl}\cdot\chi(\bar H_S,\delta,\varepsilon),\qquad \chi(\bar H_S,\delta,\varepsilon)=\max_{H^{(1,2)}_S\in B_\delta}\frac{2D\big(\omega(\beta,H^{(1)}_S),\omega(\beta,H^{(2)}_S)\big)-4\varepsilon}{\beta\|H^{(1)}_S-H^{(2)}_S\|}.
--   $$
--
--   This is the boxed main-text result: a universal lower bound on the time any quantum process needs to thermalize every Hamiltonian of a neighbourhood.
--
--   Differences from the source:
--   - encoding: $\max$ over pairs $H^{(1)},H^{(2)}$ → supremum in $\overline{\mathbb R}$ (EReal) over pairs with $\|H^{(1)}-H^{(2)}\|\neq0$ ($-\infty$ if there is none); reason: the quotient is undefined when $\|H^{(1)}-H^{(2)}\|=0$ (then the two Gibbs states coincide); the maximum need not be attained
--   - encoding: system $S$ and machine $M$ "of no restricted size" → finite index types of any cardinality for $S$ and for the ancilla $M$; reason: all tools of the paper ((A.8)–(A.13), (B.4)) are stated for density matrices; every finite dimension is allowed
--   - reading: machine Hamiltonians $V_{SM}(t)$, $H_M(t)$ with no stated regularity → a continuous Hermitian control $K(t)=V_{SM}(t)+\mathbb 1\otimes H_M(t)$ on $S\otimes M$; reason: the Schrödinger equation (3) must have a solution; continuity guarantees a unique propagator. Excluded: discontinuous or merely measurable controls and instantaneous kicks
--   - encoding: $U(t)=\mathcal T\exp\big(\tfrac{i}{\hbar}\int_0^t H_{\rm tot}\big)$ (B.2) → $U$ solves $i\hbar\,\partial_tU=H_{\rm tot}(t)U$, $U(0)=\mathbb 1$; reason: the sign in (B.2) is a slip; (3) and (C.2) fix $\dot\rho=-\tfrac{i}{\hbar}[H,\rho]$
--   - encoding: $\tau_{\rm Pl}=\hbar/(k_BT)$ → $\tau_{\rm Pl}=\hbar\beta$ ($k_B$ absorbed into $\beta$); reason: same quantity
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Result (Eq. (6)), p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Result (Eq. (6))** (p. 2). For any thermalization machine (Requirement 1) that thermalizes,
at time `τ` and within Bures angle `ε`, every Hamiltonian of the ball
`B_δ(H̄_S) = {H : ‖H − H̄_S‖ ≤ δ}` (Requirement 2, Eqs. (4)–(5)), the thermalization time satisfies
`τ ≥ τ_Pl · χ(H̄_S, δ, ε)`, `τ_Pl = ℏβ`, with
`χ(H̄_S, δ, ε) = max_{H⁽¹⁾, H⁽²⁾ ∈ B_δ} (2D(ω(β, H⁽¹⁾), ω(β, H⁽²⁾)) − 4ε)/(β‖H⁽¹⁾ − H⁽²⁾‖)`. -/
theorem result_6 {d : Type} [Fintype d] [DecidableEq d] (ℏ β : ℝ) (hℏ : 0 < ℏ) (hβ : 0 < β)
    (Mc : Machine d) (Hbar : Matrix d d ℂ) (hHbar : Hbar.IsHermitian) (δ ε τ : ℝ) (hτ : 0 ≤ τ)
    (hth : ∀ H ∈ hermBall Hbar δ, buresAngle (Mc.outS ℏ H τ) (gibbs β H) ≤ ε) :
    ((ℏ * β : ℝ) : EReal) * chiBall β Hbar δ ε ≤ (τ : EReal) := by sorry

end PlanckThermal
