-- Prove2me | Theorems.hex_0d.hex_1f.Thm_CoupledLayerCodes_balanced_surviving
-- name    : CoupledLayerCodes.balanced_surviving
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:50.185341+00:00
-- url     : https://prove2.me/theorems/0d1f21a7-4bb3-5b24-8d4c-581eb9ba6a0c
-- title:
--   Products $\prod_{t\in T}\Gamma^{(\tilde f)}(h_t)$ remain in the balanced coupled-layer code
-- statement:
--   For valid balanced coupled-layer data: if a product $\prod_{t\in T}h_t$ (over a finite set $T$) commutes with all $e(\tilde f)$ for a given representative $\tilde f$, then $\prod_{t\in T}\Gamma^{(\tilde f)}(h_t)$ remains in the code-switched group $\mathcal S$; in particular, if there is a relation $\prod_{t\in T}h_t=1$, then $\prod_{t\in T}\Gamma^{(\tilde f)}(h_t)\in\mathcal S$ for all $\tilde f$.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: "G freely permutes qubits and supports of stabilizers"; f ↦ 𝒰_g(f), h_t ↦ 𝒰_g(h_t) → free actions on the qubits of both codes and on the stabilizers of ℱ; the generators of ℋ and ℱ are G-indexed families with h_{t·g} = 𝒰_g(h_t), f_{g·s} = 𝒰_g(f_s); reason: the hypotheses are the data of the balanced coupled-layer code (BCLData.IsValid), read as in the goal
--   - reading: "the supports of e(f̃) … mutually disjoint and freely permuted by G" → IsExcFamily: non-identity operators, pairwise disjoint supports, the family of supports G-stable with Supp(e) · g = Supp(e) only for g = 1; reason: an excitation is not the identity; see Lemma 4
--   - reading: products ∏_{f ∋ q̃₂} over all stabilizers of ℱ containing q̃₂ → every qubit of Q₂ lies in finitely many stabilizers of ℱ (the data list them); reason: part of the validity of the data, as in the goal; finite codes are a special case
--   - generalization: G "freely permutes" the supports of the stabilizers of ℋ → no freeness is assumed for the action on the generators of ℋ; reason: an action that is free on the generators of ℋ is a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Surviving stabilizer products (Sec. VII), p. 25

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

namespace CoupledLayerCodes

/-- **Surviving stabilizer products** (arXiv:2608.10069v1, Sec. VII, pp. 25–26). For valid
balanced coupled-layer data: if a product `∏_{t ∈ T} h_t` commutes with all `e(f̃)` for a given
representative `f̃`, then `∏_{t ∈ T} Γ^{(f̃)}(h_t)` remains in `𝒮`; in particular, if `∏_{t ∈ T} h_t = 1`,
then `∏_{t ∈ T} Γ^{(f̃)}(h_t) ∈ 𝒮` for all `f̃`. -/
theorem balanced_surviving {G Q1 Q2 T S : Type} [Group G] (D : BCLData G Q1 Q2 T S)
    (hD : D.IsValid) :
    (∀ (s : S) (Tf : Finset T), D.repS s = s →
      (∀ i, symp (∑ t ∈ Tf, D.h t) (D.e s i) = 0) →
      ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) ∧
    (∀ Tf : Finset T, ∑ t ∈ Tf, D.h t = 0 →
      ∀ s, D.repS s = s → ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) := by sorry

end CoupledLayerCodes
