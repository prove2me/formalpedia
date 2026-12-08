-- Prove2me | Theorems.hex_0c.hex_15.Thm_CollectivityEntanglement_lemma_12
-- name    : CollectivityEntanglement.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:11.574107+00:00
-- url     : https://prove2.me/theorems/0c152c0f-ba94-5b5e-b7ad-867b014879ba
-- title:
--   Lemma 12 — coefficient bounds for the transported families E^{k→s}_i and A^{0→s}_{i,v₀}
-- statement:
--   For s ≥ 1, 0 ≤ k < s, every complex coefficient family and every fixed v0 ∈ {1,…,d^2}: ‖Σ_{i∈D_{k←s}(v)} c_iE^{k→s}_i‖ ≤ κ_k(Σ|c_i|^2)^{1/2}, κ_k := 2^{s−k−1}√(Π_{t=k+1}^s z_t); and ‖Σ_{i∈D_{0←s}(v)} c_iA^{0→s}_{i,v0}‖ ≤ κ_0^{seed}(Σ|c_i|^2)^{1/2}, κ_0^{seed} := 2^s√Z_s.
--
--   Differences from the source:
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - encoding: v₀ ∈ {1, …, d²} and the basis E_aa, E_ab + E_ba, i(E_ab − E_ba) (a < b) → v₀ = (a, b) ∈ Fin d × Fin d with E_aa (a = b), E_ab + E_ba (a < b), i(E_ba − E_ab) (a > b); reason: relabelling of the same d² operators
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 12, p. 47 (PDF 62)

import Mathlib
import Definitions.hex_10.hex_8d.Def_CollectivityEntanglement_Transport

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 12 (Supplementary p. 47, PDF 62). For `s ≥ 1`, `0 ≤ k < s`, every complex coefficient family
and every fixed `v₀`: `‖Σ_{i∈D_{k←s}(v)} c_i E^{k→s}_i‖ ≤ κ_k (Σ|c_i|²)^{1/2}` with
`κ_k := 2^{s−k−1}(Π_{t=k+1}^s z_t)^{1/2}`, and `‖Σ_{i∈D_{0←s}(v)} c_i A^{0→s}_{i,v₀}‖ ≤ κ₀^{seed}(Σ|c_i|²)^{1/2}`
with `κ₀^{seed} := 2^s Z_s^{1/2}`. -/
theorem lemma_12 (D ℓΛ d : ℕ) (hd : 2 ≤ d) (H : Hierarchy D ℓΛ d) (hH : H.IsValid) (k s : ℕ)
    (hks : k < s) (hs : s ≤ H.skel.depth) (v : H.skel.Site s) :
    (∀ c : H.skel.Site k → ℂ,
      opNorm (∑ i ∈ H.skel.desc k s v, c i • H.Etrans k s i) ≤
        H.kappa k s * Real.sqrt (∑ i ∈ H.skel.desc k s v, ‖c i‖ ^ 2)) ∧
    ∀ (a b : Fin d) (c : H.skel.Site 0 → ℂ),
      opNorm (∑ i ∈ H.skel.desc 0 s v, c i • H.Aseed s i a b) ≤
        H.kappaSeed s * Real.sqrt (∑ i ∈ H.skel.desc 0 s v, ‖c i‖ ^ 2) := by sorry

end CollectivityEntanglement
