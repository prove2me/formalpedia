-- Prove2me | Theorems.hex_46.hex_a2.Thm_PlanckThermal_eq_7
-- name    : PlanckThermal.eq_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:44.345806+00:00
-- url     : https://prove2.me/theorems/46a242a4-1481-5630-b85a-4c9e40e75911
-- title:
--   Eq. (7) — locally-exact limit $\lim\chi(\bar H,\delta,\varepsilon)=\max_\kappa\sqrt{F^{\rm th}_\kappa}/(\beta\|\kappa\|)=\tilde\chi(\bar H)$
-- statement:
--   Let $S$ have dimension at least $2$, $\beta>0$ and $\bar H$ Hermitian.
--
--   1. The maximum over Hermitian $\kappa$ with $\|\kappa\|\neq0$ of $\sqrt{F^{\rm th}_\kappa(\beta,\bar H)}/(\beta\|\kappa\|)$ is attained; its value is $\tilde\chi(\bar H)$.
--   2. For every error profile $\varepsilon(\delta)\ge0$ with $\varepsilon(\delta)/\delta\to0$ as $\delta\to0^+$,
--
--   $$
--   \tilde\chi(\bar H)=\lim_{\delta\to0^+}\chi\big(\bar H,\delta,\varepsilon(\delta)\big)=\max_{\kappa=\kappa^\dagger}\frac{\sqrt{F^{\rm th}_\kappa(\beta,\bar H)}}{\beta\|\kappa\|}.
--   $$
--
--   3. $\tilde\chi(\bar H)=\tilde\chi(\omega(\beta,\bar H))$, the quantity bounded from below in Supplemental Material D.
--
--   For locally-exact thermalization the Planckian bound thus becomes $\tau\ge\tau_{\rm Pl}\,\tilde\chi(\bar H)$, a quantity determined by the thermal QFI alone.
--
--   Differences from the source:
--   - reading: $\lim_{\varepsilon/\beta\ll\delta\to0}$ → $\delta\to0^+$ along any $\varepsilon(\delta)\ge0$ with $\varepsilon(\delta)/\delta\to0$, $\beta$ fixed; reason: this is the meaning of $\varepsilon/\beta\ll\delta$; a negative error is not an error
--   - reading: $\tilde\chi(\bar H_S)$ of Sec. III A and $\tilde\chi(\rho)$ of App. D → clause 3: $\tilde\chi(\bar H)=\tilde\chi(\omega(\beta,\bar H))$; reason: the paper identifies them via $X=\beta H$, $X'=\beta\kappa$ (App. D, "in natural units where $X=\beta H$")
--   - encoding: $\max_{\kappa=\kappa^\dagger}$ → supremum over Hermitian $\kappa$ with $\|\kappa\|\neq0$, attained (clause 1); reason: the quotient is undefined for $\|\kappa\|=0$
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: $F(\rho_\theta)=\mathrm{Tr}[\partial_\theta\rho_\theta J^{-1}_{\rho_\theta}[\partial_\theta\rho_\theta]]$ (A.13) → $\sum_{ij}2|(\partial_\theta\rho_\theta)_{ij}|^2/(p_i+p_j)$ in an eigenbasis, terms with $p_i+p_j=0$ omitted, entrywise derivative; reason: this is (A.12)–(A.13) with $J^{-1}_\rho$ acting on the support of $\rho$
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (7), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_bc.hex_19.Def_PlanckThermal_QFI
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix Filter Topology

namespace PlanckThermal

/-- **Eq. (7)** (locally-exact thermalization, p. 3). For a system of dimension at least 2,
`β > 0` and Hermitian `H̄`:
(a) the maximum over Hermitian `κ` with `‖κ‖ ≠ 0` of `√(F^th_κ(β, H̄))/(β‖κ‖)` is attained, and its
value is `χ̃(H̄)`;
(b) for every error profile `ε(δ) ≥ 0` with `ε(δ)/δ → 0` as `δ → 0⁺`,
`χ(H̄, δ, ε(δ)) → χ̃(H̄)` as `δ → 0⁺`;
(c) `χ̃(H̄) = χ̃(ω(β, H̄))`, the latter as defined in Supplemental Material D. -/
theorem eq_7 {d : Type} [Fintype d] [DecidableEq d] [Nontrivial d] (β : ℝ) (hβ : 0 < β)
    (Hbar : Matrix d d ℂ) (hHbar : Hbar.IsHermitian) :
    (∃ κ₀ : Matrix d d ℂ, κ₀.IsHermitian ∧ specSeminorm κ₀ ≠ 0 ∧
        chiTildeH β Hbar = Real.sqrt (thermalQFI β Hbar κ₀) / (β * specSeminorm κ₀) ∧
        ∀ κ : Matrix d d ℂ, κ.IsHermitian → specSeminorm κ ≠ 0 →
          Real.sqrt (thermalQFI β Hbar κ) / (β * specSeminorm κ) ≤
            Real.sqrt (thermalQFI β Hbar κ₀) / (β * specSeminorm κ₀)) ∧
    (∀ ε : ℝ → ℝ, (∀ δ, 0 < δ → 0 ≤ ε δ) →
        Tendsto (fun δ => ε δ / δ) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun δ => chiBall β Hbar δ (ε δ)) (𝓝[>] 0) (𝓝 ((chiTildeH β Hbar : ℝ) : EReal))) ∧
    chiTildeH β Hbar = chiTildeRho (gibbs β Hbar) := by sorry

end PlanckThermal
