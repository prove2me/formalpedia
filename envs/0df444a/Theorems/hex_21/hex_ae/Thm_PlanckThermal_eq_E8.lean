-- Prove2me | Theorems.hex_21.hex_ae.Thm_PlanckThermal_eq_E8
-- name    : PlanckThermal.eq_E8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:03.989374+00:00
-- url     : https://prove2.me/theorems/21ae5d7d-553d-50ef-87ed-b47cb2403064
-- title:
--   Eqs. (E.7)–(E.8) — closed-form fidelity of two-level shifts and the finite-error lower bound on $\chi$
-- statement:
--   Let $\bar H=\sum_iE_i|i\rangle\langle i|$ be Hermitian, $I_1$ a set of eigen-indices with $I_1$ and its complement $I_0$ nonempty, $\beta>0$, $\delta>0$, $0\le\alpha\le1$, $\kappa=\delta\sum_{i\in I_1}|i\rangle\langle i|$ (E.3) and $H^{(1)}=\bar H+\alpha\kappa$, $H^{(2)}=\bar H-(1-\alpha)\kappa$ (E.1). With $q_k=\sum_{i\in I_k}e^{-\beta E_i}$ and $p^*=q_0/(q_0+q_1)$:
--
--   1. $H^{(1)},H^{(2)}\in B_\delta(\bar H)$ and $\|H^{(1)}-H^{(2)}\|=\delta$;
--   2. (E.7) $\displaystyle\sqrt{F(\omega^{(1)},\omega^{(2)})}=\frac{p^*+(1-p^*)e^{(1-2\alpha)\beta\delta/2}}{\sqrt{p^*+(1-p^*)e^{-\alpha\beta\delta}}\sqrt{p^*+(1-p^*)e^{(1-\alpha)\beta\delta}}}$, $\omega^{(i)}=\omega(\beta,H^{(i)})$;
--   3. (E.8) for every $\varepsilon$, $\displaystyle\chi(\bar H,\delta,\varepsilon)\ge\frac1{\beta\delta}\Big(2\arccos\Big[\frac{p^*+(1-p^*)e^{(1-2\alpha)\beta\delta/2}}{\sqrt{p^*+(1-p^*)e^{-\alpha\beta\delta}}\sqrt{p^*+(1-p^*)e^{(1-\alpha)\beta\delta}}}\Big]-4\varepsilon\Big)$.
--
--   These explicit bounds, optimized over $\alpha$, $\delta$ and the coarse graining $p^*$, are the curves of Figs. 2, S3 and S4.
--
--   Differences from the source:
--   - encoding: temperature units $\beta=1$ → general $\beta>0$, $\delta$ replaced by $\beta\delta$ in the exponents and $1/\delta$ by $1/(\beta\delta)$; reason: the paper states that $\chi$ depends only on $\beta H$; at $\beta=1$ the Lean statement is the printed one
--   - reading: (E.4) with the normalization of $\omega^{(2)}$ printed twice → the closed forms (E.5)–(E.7); reason: (E.5)–(E.7) are the correct evaluation and are the planned statement
--   - reading: $\|\kappa\|=\delta$ (E.2) with $\kappa_i\in\{0,\delta\}$ → $I_0$, $I_1$ both nonempty; reason: otherwise $\|\kappa\|=0\neq\delta$
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (E.7)–(E.8), p. SM 9 (PDF p. 16)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eqs. (E.7)–(E.8)** (finite-error lower bounds from two-level shifts, p. SM 9; general `β`).
Let `H̄ = Σᵢ Eᵢ |i⟩⟨i|` be Hermitian, `I₁` a set of eigen-indices with `I₁` and its complement `I₀`
nonempty, `δ > 0`, `0 ≤ α ≤ 1`, `κ = δ Σ_{i ∈ I₁} |i⟩⟨i|`, `H₁ = H̄ + ακ`, `H₂ = H̄ − (1 − α)κ`
(Eqs. (E.1)–(E.3)), `q_k = Σ_{i ∈ I_k} e^{−βEᵢ}` and `p* = q₀/(q₀ + q₁)`. Then
(a) `H₁, H₂ ∈ B_δ(H̄)` and `‖H₁ − H₂‖ = δ`;
(b) `√F(ω(β, H₁), ω(β, H₂)) = (p* + (1 − p*)e^{(1−2α)βδ/2}) /
     (√(p* + (1 − p*)e^{−αβδ}) √(p* + (1 − p*)e^{(1−α)βδ}))` (E.7);
(c) for every `ε`, `χ(H̄, δ, ε) ≥ (1/(βδ)) (2 arccos[(b)] − 4ε)` (E.8). -/
theorem eq_E8 {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (hβ : 0 < β) (Hbar : Matrix d d ℂ)
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : d → ℝ)
    (hH : Hbar = U * Matrix.diagonal (fun i => (E i : ℂ)) * Uᴴ) (I₁ : Finset d)
    (hI₁ : I₁.Nonempty) (hI₀ : I₁ᶜ.Nonempty) (δ : ℝ) (hδ : 0 < δ) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    let κ : Matrix d d ℂ :=
      (δ : ℂ) • (U * Matrix.diagonal (fun i => if i ∈ I₁ then (1 : ℂ) else 0) * Uᴴ)
    let H₁ := Hbar + (α : ℂ) • κ
    let H₂ := Hbar - ((1 - α : ℝ) : ℂ) • κ
    let q₀ := ∑ i ∈ I₁ᶜ, Real.exp (-β * E i)
    let q₁ := ∑ i ∈ I₁, Real.exp (-β * E i)
    let ps := q₀ / (q₀ + q₁)
    let F : ℝ := (ps + (1 - ps) * Real.exp ((1 - 2 * α) * β * δ / 2)) /
      (Real.sqrt (ps + (1 - ps) * Real.exp (-α * β * δ)) *
        Real.sqrt (ps + (1 - ps) * Real.exp ((1 - α) * β * δ)))
    (H₁ ∈ hermBall Hbar δ ∧ H₂ ∈ hermBall Hbar δ ∧ specSeminorm (H₁ - H₂) = δ) ∧
    Real.sqrt (WildeQIT.fidelity (gibbs β H₁) (gibbs β H₂)) = F ∧
    ∀ ε : ℝ, ((((1 / (β * δ)) * (2 * Real.arccos F - 4 * ε)) : ℝ) : EReal) ≤
      chiBall β Hbar δ ε := by sorry

end PlanckThermal
