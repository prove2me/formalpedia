-- Prove2me | Theorems.hex_15.hex_f7.Thm_CollectivityEntanglement_lemma_10
-- name    : CollectivityEntanglement.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:57.093493+00:00
-- url     : https://prove2.me/theorems/15f7588f-ac84-51e5-9039-872c105c506a
-- title:
--   Lemma 10 — Schmidt off-diagonal bound
-- statement:
--   Let |ω⟩ = Σ_j λ_j|j⟩|ϕ_j⟩ be a normalized Schmidt decomposition, P = |0⟩⟨0|, Q = 1 − P on the first factor, A_p on the first factor, B_p = B_p† on the second, and ‖Σ_p c_pA_p‖ ≤ κ(Σ_p|c_p|^2)^{1/2} for every complex family (c_p). Then |Σ_p⟨ω|(PA_pQ)⊗B_p|ω⟩| ≤ κ‖Q|ω⟩‖(Σ_p‖B_p|ω⟩‖^2)^{1/2}.
--
--   Differences from the source:
--   - encoding: a normalized Schmidt decomposition |ω⟩ = Σ_jλ_j|j⟩|ϕ_j⟩, P = |0⟩⟨0| → orthonormal families e_j, ϕ_j (j < r, r ≥ 1) with λ_j ≥ 0 and ω = Σλ_j e_j ⊗ ϕ_j; |0⟩ = e₀; operators on the factors as Kronecker products; finite index set of p; reason: same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 10, p. 40 (PDF 55)

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 10 (Supplementary p. 40, PDF 55). Let `|ω⟩ = Σ_j λ_j |j⟩|ϕ_j⟩` be a normalized Schmidt
decomposition, `P = |0⟩⟨0|` and `Q = 1 − P` on the first factor, `A_p` on the first factor,
`B_p = B_p†` on the second, with `‖Σ_p c_pA_p‖ ≤ κ(Σ_p|c_p|²)^{1/2}` for every complex family
`(c_p)`. Then `|Σ_p ⟨ω|(PA_pQ) ⊗ B_p|ω⟩| ≤ κ‖Q|ω⟩‖(Σ_p ‖B_p|ω⟩‖²)^{1/2}`. -/
theorem lemma_10 {κ1 κ2 π : Type*} [Fintype κ1] [DecidableEq κ1] [Fintype κ2] [DecidableEq κ2]
    [Fintype π] (r : ℕ) (hr : 1 ≤ r) (e : Fin r → κ1 → ℂ) (φ : Fin r → κ2 → ℂ) (lams : Fin r → ℝ)
    (he : ∀ j j', inner (e j) (e j') = if j = j' then 1 else 0)
    (hφ : ∀ j j', inner (φ j) (φ j') = if j = j' then 1 else 0) (hlam : ∀ j, 0 ≤ lams j)
    (ω : κ1 × κ2 → ℂ) (hω : vnorm ω = 1)
    (hdec : ω = fun x => ∑ j, (lams j : ℂ) * e j x.1 * φ j x.2)
    (A : π → Matrix κ1 κ1 ℂ) (B : π → Matrix κ2 κ2 ℂ) (hB : ∀ p, (B p).IsHermitian) (κc : ℝ)
    (hA : ∀ c : π → ℂ, opNorm (∑ p, c p • A p) ≤ κc * Real.sqrt (∑ p, ‖c p‖ ^ 2)) :
    let P : Matrix κ1 κ1 ℂ := ketbra (e ⟨0, hr⟩) (e ⟨0, hr⟩)
    let Q : Matrix κ1 κ1 ℂ := 1 - P
    ‖∑ p, expect (Matrix.kronecker (P * A p * Q) (B p)) ω‖ ≤
      κc * vnorm (Matrix.kronecker Q (1 : Matrix κ2 κ2 ℂ) *ᵥ ω) *
        Real.sqrt (∑ p, vnorm (Matrix.kronecker (1 : Matrix κ1 κ1 ℂ) (B p) *ᵥ ω) ^ 2) := by sorry

end CollectivityEntanglement
