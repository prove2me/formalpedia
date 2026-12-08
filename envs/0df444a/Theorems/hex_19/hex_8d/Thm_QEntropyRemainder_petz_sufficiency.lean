-- Prove2me | Theorems.hex_19.hex_8d.Thm_QEntropyRemainder_petz_sufficiency
-- name    : QEntropyRemainder.petz_sufficiency
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:38.751025+00:00
-- url     : https://prove2.me/theorems/198d1056-ed1b-59f4-8a62-7a5d89e272f5
-- title:
--   Petz's condition is sufficient for equality (Section 2.2, PDF 5) — $T_\rho$ is CPT, $T_\rho(\rho_1)=\rho_{12}$, and $T_\rho(\sigma_1)=\sigma_{12}$ gives $D(\rho_{12}\|\sigma_{12})=D(\rho_1\|\sigma_1)$
-- statement:
--   Let $\rho_{12},\sigma_{12}$ be density matrices on $\mathcal H_1\otimes\mathcal H_2$ with $\rho_1=\operatorname{Tr}_2\rho_{12}$ positive definite, $\sigma_1=\operatorname{Tr}_2\sigma_{12}$, and $T_\rho(\tau_1)=\rho_{12}^{1/2}(\rho_1^{-1/2}\tau_1\rho_1^{-1/2}\otimes I_2)\rho_{12}^{1/2}$. Then
--
--   1. $T_\rho$ is a linear, completely positive, trace preserving map from operators on $\mathcal H_1$ to operators on $\mathcal H_1\otimes\mathcal H_2$;
--   2. $T_\rho(\rho_1)=\rho_{12}$;
--   3. if $T_\rho(\sigma_1)=\sigma_{12}$ (Petz's condition) and $\operatorname{supp}\rho_{12}\subseteq\operatorname{supp}\sigma_{12}$, then $D(\rho_{12}\|\sigma_{12})=D(\rho_1\|\sigma_1)$.
--
--   Differences from the source:
--   - reading: density matrices on Hilbert spaces H1, H2, … (dimension not stated) → matrices over finite index types (finite-dimensional spaces); reason: the paper works with density matrices, matrix logarithms and Golden–Thompson throughout and its Example is N-dimensional; it states no trace-class or finite-entropy hypothesis that an infinite-dimensional reading would need
--   - reading: ρ1^{−1/2} (invertibility not stated) → ρ1 positive definite as a hypothesis; ρ1^{−1/2} = (√ρ1)⁻¹; reason: ρ1^{−1/2} exists only for invertible ρ1
--   - reading: T_ρ(τ1) 'for any density matrix τ1 on H1', 'This T_ρ is a CPT map' → T_ρ given by the same formula on all operators τ1; CPT stated for the ℂ-linear map it defines; reason: complete positivity and trace preservation are properties of the linear map on B(H1)
--   - encoding: D(ρ12‖σ12) = D(ρ1‖σ1) with possibly infinite values → hypothesis supp ρ12 ⊆ supp σ12 in clause 3, D real-valued; reason: if T_ρ(σ1) = σ12 and the inclusion fails, σ1 is singular, so D(ρ1‖σ1) = +∞ = D(ρ12‖σ12) and the paper's equality is ∞ = ∞; the hypothesis excludes only that case
--   - encoding: Hilbert spaces H1, H2 → index types in Type (universe 0); reason: the published IsCPTP is stated for index types in Type; every finite dimension is covered
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Petz's condition is sufficient for equality (Section 2.2, PDF 5), p. 5

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace
import Definitions.hex_b2.hex_a6.Def_QEntropyRemainder_PetzMap

open scoped Matrix ComplexOrder Kronecker

namespace QEntropyRemainder

open QAlgorithms (IsDensityMatrix)
open MomentPolytopes.QuantumFunctionals (IsCPTP)

/-- **Petz's condition is sufficient for equality** (arXiv:1402.3840v2, Section 2.2, p. 5).
Let `ρ₁₂`, `σ₁₂` be density matrices on `H₁ ⊗ H₂` with `ρ₁ = Tr₂ ρ₁₂` positive definite, and
`T_ρ(τ₁) = ρ₁₂^{1/2} (ρ₁^{−1/2} τ₁ ρ₁^{−1/2} ⊗ I₂) ρ₁₂^{1/2}`. Then
(a) `T_ρ` is a (linear) completely positive trace preserving map;
(b) `T_ρ(ρ₁) = ρ₁₂`;
(c) if `T_ρ(σ₁) = σ₁₂` (Petz's condition) and `supp ρ₁₂ ⊆ supp σ₁₂`, then
  `D(ρ₁₂‖σ₁₂) = D(ρ₁‖σ₁)`. -/
theorem petz_sufficiency {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hρ₁pd : (ptrace2 ρ).PosDef) :
    (∃ T : Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ, ⇑T = petzMap ρ ∧ IsCPTP T) ∧
      petzMap ρ (ptrace2 ρ) = ρ ∧
      (petzMap ρ (ptrace2 σ) = σ → SuppLE ρ σ →
        relEntropy ρ σ = relEntropy (ptrace2 ρ) (ptrace2 σ)) := by sorry

end QEntropyRemainder
