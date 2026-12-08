-- Prove2me | Theorems.hex_32.hex_b8.Thm_RenyiCMI_corollary_27
-- name    : RenyiCMI.corollary_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:34.868484+00:00
-- url     : https://prove2.me/theorems/32b880f3-334b-50f6-8418-3f2b3e7a1363
-- title:
--   Corollary 27: $\tilde\Delta_\alpha(\rho,\rho_{AC},\rho_C,\rho_{BC})\ge0$ and $\tilde I_\alpha(A;B|C)_\rho\ge0$ for $\alpha\in[1/2,1)\cup(1,\infty)$, positive definite $\rho$
-- statement:
--   For every positive definite state $\rho_{ABC}$ and $\alpha\in[1/2,1)\cup(1,\infty)$:
--   $$\tilde\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\rho_{BC})\ge0,\qquad\tilde I_\alpha(A;B|C)_\rho\ge0\ \ (6.13).$$
--
--   Differences from the source:
--   - reading: "We can employ the monotonicity inequalities from Lemma 13 … some … This includes Δ̃_α(ρ, ρ_AC, ρ_C, ρ_BC) and the one from (6.13)" → the two named instances, for positive definite ρ_ABC (Section 6.2's standing restriction); reason: "Lemma 13" is a typo for Lemma 23 (the inequalities for Δ̃_α and the range [1/2,1) ∪ (1,∞) are Lemma 23's); "some" is specified only through the named instances
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Corollary 27, p. 24 (PDF 24)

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

/-- **Corollary 27** (arXiv:1403.6102v6, p. 24). For positive definite `ρ_ABC` and
`α ∈ [1/2,1) ∪ (1,∞)`: `Δ̃_α(ρ_ABC, ρ_AC, ρ_C, ρ_BC) ≥ 0` and `Ĩ_α(A;B|C)_ρ ≥ 0` (6.13). -/
theorem corollary_27 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) (α : ℝ) (hα : α ∈ Set.Ico (1 / 2) 1 ∪ Set.Ioi 1) :
    0 ≤ deltaTα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) α ∧ 0 ≤ sandwichedRenyiCMI ρ α := by sorry

end RenyiCMI
