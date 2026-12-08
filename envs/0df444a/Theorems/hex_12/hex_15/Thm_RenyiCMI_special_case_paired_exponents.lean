-- Prove2me | Theorems.hex_12.hex_15.Thm_RenyiCMI_special_case_paired_exponents
-- name    : RenyiCMI.special_case_paired_exponents
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:42.07652+00:00
-- url     : https://prove2.me/theorems/1215fbe0-f30a-5917-b93d-ebf76555ba0d
-- title:
--   Section 8.3, Eqs. (8.16)-(8.17): $\tilde\Delta_\alpha\le\tilde\Delta_\beta$ for $1/\alpha+1/\beta=2$ and $\Delta_\alpha\le\Delta_\beta$ for $\alpha+\beta=2$, all orderings
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\omega_C,\theta_{BC}$ be positive definite states. For every ordering: $\tilde\Delta_\alpha\le\tilde\Delta_\beta$ whenever $0<\alpha\le\beta$, $\alpha\ne1$ and $1/\alpha+1/\beta=2$ (so $\alpha\in(1/2,1)$, $\beta=\alpha/(2\alpha-1)$); and $\Delta_\alpha\le\Delta_\beta$ whenever $0\le\alpha\le\beta$, $\alpha\ne1$ and $\alpha+\beta=2$ (so $\alpha\in[0,1)$, $\beta=2-\alpha$).
--
--   Differences from the source:
--   - reading: "true for 0 ≤ α ≤ β and such that 1/α + 1/β = 2" (resp. α + β = 2), with the justification "α/(1 − α) = −β(1 − β)" → 0 < α ≤ β, α ≠ 1, 1/α + 1/β = 2 (resp. 0 ≤ α ≤ β, α ≠ 1, α + β = 2), all six orderings; reason: α = β = 1 is outside the definitions and α = 0 has no finite partner β; the printed −β(1 − β) is a typo for −β/(1 − β) and does not affect the statement
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Section 8.3, Eqs. (8.16)-(8.17): monotonicity for 1/α+1/β=2 and α+β=2, p. 31 (PDF 31)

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

/-- **Section 8.3, Eqs. (8.16)-(8.17)** (arXiv:1403.6102v6, p. 31). For positive definite
`ρ_ABC, τ_AC, ω_C, θ_BC` and every ordering: `Δ̃_α ≤ Δ̃_β` whenever `0 < α ≤ β`, `α ≠ 1` and
`1/α + 1/β = 2`; and `Δ_α ≤ Δ_β` whenever `0 ≤ α ≤ β`, `α ≠ 1` and `α + β = 2`. -/
theorem special_case_paired_exponents {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hρpd : ρ.PosDef) (hτpd : τ.PosDef) (hθpd : θ.PosDef) (hωpd : ω.PosDef) :
    (∀ (o : Ordering) (α β : ℝ), 0 < α → α ≤ β → α ≠ 1 → 1 / α + 1 / β = 2 →
      deltaTα o ρ τ ω θ α ≤ deltaTα o ρ τ ω θ β) ∧
    (∀ (o : Ordering) (α β : ℝ), 0 ≤ α → α ≤ β → α ≠ 1 → α + β = 2 →
      deltaα o ρ τ ω θ α ≤ deltaα o ρ τ ω θ β) := by sorry

end RenyiCMI
