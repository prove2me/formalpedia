-- Prove2me | Theorems.hex_36.hex_5e.Thm_CollectivityEntanglement_proposition_6
-- name    : CollectivityEntanglement.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:22:16.569047+00:00
-- url     : https://prove2.me/theorems/365ee1ae-c16b-5ea3-8a45-76ed8b220b46
-- title:
--   Proposition 6 — the reflection bootstrap
-- statement:
--   Let |ω⟩ be the unique ground state of Hermitian K, ground energy E0(K), gap δ > 0. At a fixed site let ρ be the reduced state, p0 = 1 − q its largest eigenvalue, |0⟩ a top eigenvector, P := |0⟩⟨0|, Q := 1 − P, u0 := P − Q, δ_refl := ⟨ω|u0†Ku0|ω⟩ − E0(K). Suppose δ_refl ≤ A√q. If p0 ≥ 1/2 then q ≤ A^2/(4δ^2) and δ_refl ≤ A^2/(2δ). One sufficient condition for p0 > 1/2 is that every one-site unitary u with [u, ρ] = 0 obeys 0 ≤ ⟨ω|u†Ku|ω⟩ − E0(K) ≤ A < δ/2.
--
--   Differences from the source:
--   - encoding: one-site unitary u with [u, ρ] = 0 → U ⊗ 1 with U unitary and Uρ = ρU; the "one sufficient condition" is the second conjunct, stated without the hypothesis δ_refl ≤ A√q, as in the paper; reason: same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 6, p. 23 (PDF 38)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 6 (Supplementary p. 23, PDF 38). Let `|ω⟩` be the unique ground state of a
Hermitian `K` with ground energy `E₀(K)` and gap `δ > 0`. At a fixed site let `ρ` be the reduced
state, `p₀ = 1 − q` its largest eigenvalue, `|0⟩` a normalized top eigenvector, `P := |0⟩⟨0|`,
`Q := 1 − P`, `u₀ := P − Q`, `δ_refl := ⟨ω|u₀†Ku₀|ω⟩ − E₀(K)`. Suppose `δ_refl ≤ A√q`. If `p₀ ≥ 1/2`
then `q ≤ A²/(4δ²)` and `δ_refl ≤ A²/(2δ)`. One sufficient condition for `p₀ > 1/2` is that every
one-site unitary `u` with `[u, ρ] = 0` obeys `0 ≤ ⟨ω|u†Ku|ω⟩ − E₀(K) ≤ A < δ/2`. -/
theorem proposition_6 {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (K : Op dims)
    (hK : K.IsHermitian) (ω : Vec dims) (E δ : ℝ) (hδ : 0 < δ) (hω : IsGappedGroundState K ω E δ)
    (i0 : ι) (e0 : Fin (dims i0) → ℂ) (he0 : IsTopEigvec (siteState ω i0) e0) (A : ℝ) :
    let p0 := lamMax (siteState ω i0)
    let q := 1 - p0
    let P : Op dims := siteOp i0 (Ploc e0)
    let u0 : Op dims := P - (1 - P)
    let δrefl := (expect (u0ᴴ * K * u0) ω).re - E
    (δrefl ≤ A * Real.sqrt q → 1 / 2 ≤ p0 →
        q ≤ A ^ 2 / (4 * δ ^ 2) ∧ δrefl ≤ A ^ 2 / (2 * δ)) ∧
    ((∀ U : Matrix (Fin (dims i0)) (Fin (dims i0)) ℂ, U ∈ Matrix.unitaryGroup (Fin (dims i0)) ℂ →
        U * siteState ω i0 = siteState ω i0 * U →
        0 ≤ (expect ((siteOp i0 U)ᴴ * K * siteOp i0 U) ω).re - E ∧
        (expect ((siteOp i0 U)ᴴ * K * siteOp i0 U) ω).re - E ≤ A) →
      A < δ / 2 → 1 / 2 < p0) := by sorry

end CollectivityEntanglement
