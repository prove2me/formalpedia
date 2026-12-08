-- Prove2me | Theorems.hex_23.hex_61.Thm_RenyiCMI_special_case_classical
-- name    : RenyiCMI.special_case_classical
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:38.438435+00:00
-- url     : https://prove2.me/theorems/236132dd-7cae-5050-bc15-d9f0256d9b0e
-- title:
--   Section 8.3 special case: $\Delta_\alpha$ and $\tilde\Delta_\alpha$ at the marginals are non-decreasing in $\alpha$ for classical positive definite $\rho_{ABC}$
-- statement:
--   Let $\rho_{ABC}=\sum_{a,b,c}p(a,b,c)|a\rangle\langle a|\otimes|b\rangle\langle b|\otimes|c\rangle\langle c|$ be a classical positive definite state (orthonormal bases of $H_A,H_B,H_C$). Then Conjecture 34 holds for $\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\rho_{BC})$ and $\tilde\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\rho_{BC})$: the first is non-decreasing in $\alpha$ for $0\le\alpha\le\beta$, $\alpha,\beta\ne1$, the second for $0<\alpha\le\beta$, $\alpha,\beta\ne1$.
--
--   Differences from the source:
--   - reading: "for classical states ρ_ABC, the conjecture is clearly true for Δ_α(ρ, ρ_AC, ρ_C, ρ_BC) and Δ̃_α(ρ, ρ_AC, ρ_C, ρ_BC)" → IsClassical ρ (diagonal after a local unitary U_A ⊗ U_B ⊗ U_C) and positive definite, monotone for 0 ≤ α ≤ β (Δ_α), 0 < α ≤ β (Δ̃_α), α, β ≠ 1, across α = 1 included; reason: Conjecture 34's standing hypothesis ρ ∈ S(H)++ and its range 0 ≤ α ≤ β; Δ̃_α is defined only for α > 0, α ≠ 1
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Section 8.3 special case: classical states, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Section 8.3 special case: classical states** (arXiv:1403.6102v6, p. 29). For a classical
positive definite `ρ_ABC`, `Δ_α(ρ_ABC, ρ_AC, ρ_C, ρ_BC)` is non-decreasing in `α` on
`[0,1) ∪ (1,∞)` and `Δ̃_α(ρ_ABC, ρ_AC, ρ_C, ρ_BC)` on `(0,1) ∪ (1,∞)` (Conjecture 34 for these
quantities). -/
theorem special_case_classical {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) (hcl : IsClassical ρ) :
    (∀ α β : ℝ, 0 ≤ α → α ≤ β → α ≠ 1 → β ≠ 1 →
      deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) α ≤ deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) β) ∧
    (∀ α β : ℝ, 0 < α → α ≤ β → α ≠ 1 → β ≠ 1 →
      deltaTα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) α ≤ deltaTα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) β) := by sorry

end RenyiCMI
