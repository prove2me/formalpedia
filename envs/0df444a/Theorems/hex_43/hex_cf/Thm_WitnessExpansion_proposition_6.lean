-- Prove2me | Theorems.hex_43.hex_cf.Thm_WitnessExpansion_proposition_6
-- name    : WitnessExpansion.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:49:59.955922+00:00
-- url     : https://prove2.me/theorems/43cf983d-9bf8-5047-b0a9-f42bc4662568
-- title:
--   Proposition 6 — Eulerian moment formula
-- statement:
--   For a state $\rho$ on $\mathbb C^d$ ($d\ge2$) and $\ell\in\mathbb N$, with $\xi(U_\theta,\rho)=\sum_{j\ne k}\langle j|\rho|k\rangle e^{i(\theta_j-\theta_k)}$ (B8), $\mathbb E_{U\sim\mu_{U_{\rm diag}}}[\xi(U,\rho)^\ell]=\ell!\sum_{M\in E_\ell}\prod_{j\ne k}\langle j|\rho|k\rangle^{M_{jk}}/M_{jk}!$ (B12).
--
--   Differences from the source:
--   - encoding: E_{U∼μ_{U_diag}} = uniform average over θ ∈ [0,2π)^d (B4) → integral against haarProb (diagUnitaries d); reason: the Haar measure of the torus U_diag(d) is the image of the uniform measure on θ
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: ξ(U_θ, ρ) (B8) → xiFun d ρ U = (d−1)Tr(U†ΞUρ); reason: equal by (B8)
-- source:
--   arXiv:2606.27105v1, Proposition 6, p. 25

import Mathlib
import Definitions.hex_f4.hex_66.Def_WitnessExpansion_Coherence

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Proposition 6** (Eulerian moment formula), arXiv:2606.27105v1, p. 25. For a state `ρ` on
`ℂ^d` (`d ≥ 2`) and `ℓ ∈ ℕ`, with `ξ(U,ρ) = (d−1)Tr(U†ΞUρ) = Σ_{j≠k}⟨j|ρ|k⟩e^{i(θ_j−θ_k)}` (B8),
`E_{U∼μ_{U_diag}}[ξ(U,ρ)^ℓ] = ℓ! Σ_{M∈E_ℓ} Π_{j≠k} ⟨j|ρ|k⟩^{M_{jk}}/M_{jk}!` (B12). -/
theorem proposition_6 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsState ρ)
    (ℓ : ℕ) :
    ∫ U, (xiFun d ρ U) ^ ℓ ∂(haarProb (diagUnitaries d)) =
      (ℓ.factorial : ℂ) * eulerianSum d ℓ ρ := by sorry

end WitnessExpansion
