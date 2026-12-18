-- Prove2me | Theorems.hex_3b.hex_fb.Thm_WitnessExpansion_theorem_3
-- name    : WitnessExpansion.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:16.041056+00:00
-- url     : https://prove2.me/theorems/3bfb4d65-88cb-5845-a732-7fa2d103ac7e
-- title:
--   Theorem 3 — PPT-like WE $\infty$-criterion for entanglement (corrected: $d\ge2$ for (36))
-- statement:
--   With $|\Phi_d\rangle=\sum_{j}|j,j\rangle/\sqrt d$ and $\mathrm{ME}_d=\{(U_A\otimes U_B)|\Phi_d\rangle\mid U_A,U_B\in U(d)\}$ (34): for every state $\rho$ on $\mathcal H_A\otimes\mathcal H_B$, the minimum $m=\min_{|\Phi\rangle\in\mathrm{ME}_d}\langle\Phi|\rho^{T_B}|\Phi\rangle$ exists and $\lim_{\alpha\to\infty}\|\rho\|_{\tilde S,U_{\rm loc}(d,d),\alpha}=1-d\,m$ (35); for $d\ge2$, $\lim_{\alpha\to\infty}C_{\tilde S,U_{\rm loc}(d,d),\alpha}=1$ (36); and if $\langle\Phi|\rho^{T_B}|\Phi\rangle<0$ for some $|\Phi\rangle\in\mathrm{ME}_d$, then $\rho\notin\mathrm{Sep}$ (37).
--
--   Differences from the source:
--   - correction: (36) lim_{α→∞} C_{S̃,U_loc(d,d),α} = 1 for every d → (36) for d ≥ 2; reason: at d = 1, S = I and S̃ = 0, so C_α = 0 for every α and the limit is 0 ≠ 1 (d = 1 is the boundary case, and S is a resource witness (p. 7, it detects (|0,1⟩−|1,0⟩)/√2) only for d ≥ 2 (boundary convention)); (35) and (37) are kept for every d
--   - encoding: min_{|Φ⟩∈ME_d} ⟨Φ|ρ^{T_B}|Φ⟩ → existence of a least element m of {Re⟨Φ|ρ^{T_B}|Φ⟩ | Φ ∈ ME_d} and the limit stated for it; reason: the minimum exists (compact orbit) and ⟨Φ|ρ^{T_B}|Φ⟩ is real
--   - encoding: α → ∞ → α → ∞ through ℕ (Filter.atTop on ℕ), natural-order norms of Eq. (9); reason: the WE α-norm is defined by Eq. (9) for α ∈ ℕ₊
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
-- source:
--   arXiv:2606.27105v1, Theorem 3, p. 8

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 3** (PPT-like WE ∞-criterion for entanglement), arXiv:2606.27105v1, p. 8. With
`|Φ_d⟩ = Σ_j|j,j⟩/√d` and `ME_d = {(U_A⊗U_B)|Φ_d⟩}` (34): for every state `ρ`, the minimum
`m = min_{|Φ⟩∈ME_d}⟨Φ|ρ^{T_B}|Φ⟩` exists and `lim_{α→∞}‖ρ‖_{S̃,U_loc(d,d),α} = 1 − d·m` (35);
for `d ≥ 2`, `lim_{α→∞} C_{S̃,U_loc(d,d),α} = 1` (36); and if `⟨Φ|ρ^{T_B}|Φ⟩ < 0` for some
`|Φ⟩ ∈ ME_d` then `ρ ∉ Sep` (37). Limits along `α ∈ ℕ₊`. -/
theorem theorem_3 (d : ℕ) (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ) :
    (∃ m : ℝ, IsLeast {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re} m) ∧
    (∀ m : ℝ, IsLeast {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re} m →
      Tendsto (fun α : ℕ => weNorm (swapStd d) (localUnitaries d) α ρ) atTop
        (𝓝 (1 - (d : ℝ) * m))) ∧
    (2 ≤ d →
      Tendsto (fun α : ℕ => weThreshold (swapStd d) (localUnitaries d) α (sepStates d)) atTop
        (𝓝 1)) ∧
    ((∃ Φ ∈ maxEntOrbit d, (expect (partialTransposeB ρ) Φ).re < 0) → ρ ∉ sepStates d) := by sorry

end WitnessExpansion
