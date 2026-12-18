-- Prove2me | Theorems.hex_34.hex_23.Thm_CollectivityEntanglement_claim_3
-- name    : CollectivityEntanglement.claim_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:21.634822+00:00
-- url     : https://prove2.me/theorems/342344f9-8427-5dca-940d-799ac81e9895
-- title:
--   Claim 3 — centered on-site off-diagonal block ‖Q_ih́_iP_i‖
-- statement:
--   The centered on-site term satisfies ‖Q_i h́_i P_i‖ ≤ ‖⟨ϕ0|_{i^c} H́_{i,i^c} |ϕ0⟩_{i^c}‖ + (ḡ/λ_{0,i})(1 + 1/λ_{0,i})√q_i.
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: q_i := ⟨Ω|Q_i|Ω⟩ = 1 − λ_{0,i}², q_* := max_i q_i, λ_* := (1 − q_*)^{1/2} → q_i := 1 − λ_max(ρ_i), q_* := ⨆_i q_i, λ_* := (1 − q_*)^{1/2}; reason: for the top-eigenvector reference vectors of (S.17) both expressions coincide; the maximum over the finite nonempty site set is the supremum
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Claim 3, p. 10 (PDF 25)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Claim 3 (Supplementary p. 10, PDF 25). Under the microscopic assumptions, with the reference
vectors of Eq. (S.17), the centered on-site term satisfies
`‖Q_i h́_i P_i‖ ≤ ‖⟨ϕ₀|_{i^c} H́_{i,i^c} |ϕ₀⟩_{i^c}‖ + (ḡ/λ_{0,i})(1 + 1/λ_{0,i})√q_i`. -/
theorem claim_3 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ)
    (hmic : MicroAssump bc α J μ0 gbar Δ h Ω E) (e : RefVecs (microDims D ℓ d)) (he : IsRefOf Ω e) (i : Site D ℓ) :
    let lam0 := Real.sqrt (lamMax (siteState Ω i))
    opNorm (Qproj e i * (h.center e).h1 i * Pproj e i) ≤
      opNorm (condOp i (phi0 Ω e i) ((h.center e).inter {i} (Finset.univ.erase i))) +
        gbar / lam0 * (1 + 1 / lam0) * Real.sqrt (qOcc Ω i) := by sorry

end CollectivityEntanglement
