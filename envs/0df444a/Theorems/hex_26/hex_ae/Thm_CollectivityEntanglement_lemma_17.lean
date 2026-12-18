-- Prove2me | Theorems.hex_26.hex_ae.Thm_CollectivityEntanglement_lemma_17
-- name    : CollectivityEntanglement.lemma_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:00.450468+00:00
-- url     : https://prove2.me/theorems/26ae9800-4a35-5a5c-ac8b-c742d93f4452
-- title:
--   Lemma 17 — entropy of an orthogonal superposition: S_A(ψ) ≤ r[H(p) + Σp_jS_A(ψ_j)]
-- statement:
--   Let normalized mutually orthogonal |ψ_j⟩ and probabilities p_j satisfy |ψ⟩ = Σ_{j=1}^r √p_j|ψ_j⟩. For any bipartition, S_A(|ψ⟩) ≤ r[H(p) + Σ_{j=1}^r p_jS_A(|ψ_j⟩)]; zero-probability terms may be omitted.
--
--   Differences from the source:
--   - encoding: "for any bipartition", |ψ_j⟩ normalized mutually orthogonal, probabilities p_j → a product space κ_A × κ_B, an orthonormal family ψ_j (j < r), p_j ≥ 0 with Σp_j = 1; H(p) with natural logarithm; reason: same instances (zero-probability terms allowed, which the paper says may be omitted)
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 17, p. 65 (PDF 80)

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 17 (Supplementary p. 65, PDF 80). Let normalized, mutually orthogonal `|ψ_j⟩` and
probabilities `p_j` satisfy `|ψ⟩ = Σ_{j=1}^r √p_j |ψ_j⟩`. For any bipartition,
`S_A(|ψ⟩) ≤ r[H(p) + Σ_{j=1}^r p_j S_A(|ψ_j⟩)]` (natural logarithms). -/
theorem lemma_17 {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (r : ℕ) (ψs : Fin r → κA × κB → ℂ) (hψs : ∀ j j', inner (ψs j) (ψs j') = if j = j' then 1 else 0)
    (p : Fin r → ℝ) (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    bipEntropy (fun x => ∑ j, (Real.sqrt (p j) : ℂ) * ψs j x) ≤
      r * (shannon p + ∑ j, p j * bipEntropy (ψs j)) := by sorry

end CollectivityEntanglement
