-- Prove2me | Theorems.hex_21.hex_c4.Thm_RenyiCMI_proposition_29
-- name    : RenyiCMI.proposition_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:12.745919+00:00
-- url     : https://prove2.me/theorems/21c417ce-f7bc-548f-9f90-93f15c9bf75c
-- title:
--   Proposition 29: $\tilde\Delta_\alpha\to\Delta_{\max}$ as $\alpha\to\infty$, positive definite arguments
-- statement:
--   For positive definite states $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$,
--   $$\lim_{\alpha\to\infty}\tilde\Delta_\alpha(\rho_{ABC},\tau_{AC},\omega_C,\theta_{BC})=\Delta_{\max}(\rho_{ABC},\tau_{AC},\omega_C,\theta_{BC}),\qquad(6.48)$$
--   with $\Delta_{\max}=\inf\{\lambda:\rho\le e^\lambda\tau^{1/2}\omega^{-1/2}\theta\omega^{-1/2}\tau^{1/2}\}$.
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: Δ_max by (6.41) = (6.42) → deltaMax by the operator-inequality form (6.42): EReal sInf of {λ : e^λ K − ρ ⪰ 0}; reason: (6.41) = (6.42) for positive definite arguments, as printed
--   - encoding: lim_{α→∞} → Tendsto … atTop (𝓝 …) in EReal; reason: same limit
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Proposition 29, p. 24 (PDF 24)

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

/-- **Proposition 29** (arXiv:1403.6102v6, p. 24, Eq. (6.48)). For positive definite
`ρ_ABC, τ_AC, θ_BC, ω_C`, `Δ̃_α(ρ, τ, ω, θ) → Δ_max(ρ, τ, ω, θ)` as `α → ∞`. -/
theorem proposition_29 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hρpd : ρ.PosDef) (hτpd : τ.PosDef) (hθpd : θ.PosDef) (hωpd : ω.PosDef) :
    Tendsto (fun α => deltaTα .tau_omega_theta ρ τ ω θ α) atTop
      (𝓝 (deltaMax .tau_omega_theta ρ τ ω θ)) := by sorry

end RenyiCMI
