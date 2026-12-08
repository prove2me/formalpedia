-- Prove2me | Theorems.hex_2f.hex_e4.Thm_WitnessExpansion_corollary_1
-- name    : WitnessExpansion.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:01.446183+00:00
-- url     : https://prove2.me/theorems/2fe4bc83-59ba-536b-aafe-67db4d7a27a7
-- title:
--   Corollary 1 — WE 2- and 3-norms for entanglement
-- statement:
--   For every state $\rho$ on $\mathbb C^d\otimes\mathbb C^d$ with $d\ge2$: $\|\rho\|^2_{\tilde S,U_{\rm loc},2}=1-\frac2d+\frac{1+r_2-(r_{2,A}+r_{2,B})/d}{d^2-1}$ (28); and for $d\ge3$, $\|\rho\|^3_{\tilde S,U_{\rm loc},3}=1-\frac3d+\frac{3(1+r_2-(r_{2,A}+r_{2,B})/d)}{d^2-1}-\frac{\Delta_3(\rho)}{d(d^2-1)(d^2-4)}$ (29) with $\Delta_3=(d^2-2)(1+3r_2+2\tau_3)-3d(r_{2,A}+r_{2,B}+2u_A+2u_B)+4(r_{3,A}+r_{3,B}+3v+r_3)$ (30) and the moments $r_k=\mathrm{Tr}\rho^k$, $r_{k,A}=\mathrm{Tr}\rho_A^k$, $r_{k,B}=\mathrm{Tr}\rho_B^k$, $u_A=\mathrm{Tr}[\rho^2(\rho_A\otimes I)]$, $u_B=\mathrm{Tr}[\rho^2(I\otimes\rho_B)]$, $\tau_3=\mathrm{Tr}[(\rho^{T_B})^3]$, $v=\mathrm{Tr}[\rho(\rho_A\otimes\rho_B)]$ (31).
--
--   Differences from the source:
--   - encoding: (28) for every local dimension d → (28) for d ≥ 2; reason: (28) divides by d² − 1 and is undefined at d = 1; the condition only excludes that undefined case
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: moments r_2, …, v (31) → real parts of the corresponding traces; reason: they are traces of Hermitian operators (or of ρ^{T_B} powers), hence real
-- source:
--   arXiv:2606.27105v1, Corollary 1, p. 7

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Corollary 1** (WE 2,3-norms for entanglement), arXiv:2606.27105v1, p. 7. For every state `ρ`
on `ℂ^d ⊗ ℂ^d` with `d ≥ 2`,
`‖ρ‖²_{S̃,U_loc,2} = 1 − 2/d + (1 + r_2 − (r_{2,A}+r_{2,B})/d)/(d²−1)` (28), and for `d ≥ 3`,
`‖ρ‖³_{S̃,U_loc,3} = 1 − 3/d + 3(1 + r_2 − (r_{2,A}+r_{2,B})/d)/(d²−1) − Δ_3(ρ)/(d(d²−1)(d²−4))`
(29) with `Δ_3` of (30) and the moments of (31). -/
theorem corollary_1 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ) :
    let ρA := ptraceB ρ
    let ρB := ptraceA ρ
    let r2 : ℝ := (ρ ^ 2).trace.re
    let r3 : ℝ := (ρ ^ 3).trace.re
    let r2A : ℝ := (ρA ^ 2).trace.re
    let r2B : ℝ := (ρB ^ 2).trace.re
    let r3A : ℝ := (ρA ^ 3).trace.re
    let r3B : ℝ := (ρB ^ 3).trace.re
    let uA : ℝ := (ρ ^ 2 * (ρA ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).trace.re
    let uB : ℝ := (ρ ^ 2 * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ ρB)).trace.re
    let τ3 : ℝ := (partialTransposeB ρ ^ 3).trace.re
    let v : ℝ := (ρ * (ρA ⊗ₖ ρB)).trace.re
    let dd : ℝ := d
    let Δ3 : ℝ := (dd ^ 2 - 2) * (1 + 3 * r2 + 2 * τ3) - 3 * dd * (r2A + r2B + 2 * uA + 2 * uB) +
      4 * (r3A + r3B + 3 * v + r3)
    weMoment (swapStd d) (localUnitaries d) 2 ρ =
        1 - 2 / dd + (1 + r2 - (r2A + r2B) / dd) / (dd ^ 2 - 1) ∧
      (3 ≤ d → weMoment (swapStd d) (localUnitaries d) 3 ρ =
        1 - 3 / dd + 3 * (1 + r2 - (r2A + r2B) / dd) / (dd ^ 2 - 1) -
          Δ3 / (dd * (dd ^ 2 - 1) * (dd ^ 2 - 4))) := by sorry

end WitnessExpansion
