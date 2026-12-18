-- Prove2me | Theorems.hex_27.hex_65.Thm_CoupledLayerCodes_lemma_5
-- name    : CoupledLayerCodes.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:51.341762+00:00
-- url     : https://prove2.me/theorems/2765940e-6a69-5c58-bb28-236ce840d72e
-- title:
--   Lemma 5 — overlap of $A(q_1,\tilde f)$ and $A(q_1',\tilde f')$ for different representatives
-- statement:
--   **Lemma 5.** In the setting of Lemma 3, with single-Pauli excitations $P_{q_1}$ for $\tilde f$ and $P'_{q_1}$ for $\tilde f'$ (non-identity single-qubit Paulis): the supports of $A(q_1,\tilde f)$ and $A(q_1',\tilde f')$ overlap (in the layers; for $\tilde f\neq\tilde f'$ their auxiliary parts act on different systems) if and only if there exists a unique $g\in G$ such that $q_1'=q_1\cdot g$ and $\mathrm{Supp}(\tilde f)\cap\mathrm{Supp}(\mathcal U_g(\tilde f'))\ne\emptyset$.
--
--   Differences from the source:
--   - reading: "The supports of A(q₁, f̃) and A(q₁′, f̃′) overlap" for different representatives → the layer parts have intersecting supports; reason: for f̃ ≠ f̃′ the auxiliary systems Q^{(f̃)}, Q^{(f̃′)} are disjoint, so this is the overlap of the operators
--   - generalization: P, P′ "of type ty(f̃) and ty(f̃′)"; f̃, f̃′ stabilizers → any non-identity single-qubit Paulis P, P′ and any operators f̃, f̃′ (also f̃ = f̃′); reason: only P, P′ ≠ 1 and the supports are used; the paper's case is a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Lemma 5, p. 39

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical

namespace CoupledLayerCodes

/-- **Lemma 5** (arXiv:2608.10069v1, Appendix C, p. 39). For single-Pauli excitations of types
`ty(f̃)` and `ty(f̃')` (`P`, `P'`): the supports of `A(q₁, f̃)` and `A(q₁', f̃')` (in the layers; for
`f̃ ≠ f̃'` the auxiliary parts act on different systems) overlap if and only if there exists a unique
`g ∈ G` such that `q₁' = q₁ · g` and `Supp(f̃) ∩ Supp(𝒰_g(f̃')) ≠ ∅`. -/
theorem lemma_5 {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (P P' : PauliType) (F F' : Pauli Q2) (q1 q1' : Q1) :
    ((layerA act1 c rep2 elt2 (pauliAt P q1) F).support ∩
        (layerA act1 c rep2 elt2 (pauliAt P' q1') F').support).Nonempty ↔
      ∃! g : G, q1' = act1 q1 g ∧ (F.support ∩ (actL act2 c g F').support).Nonempty := by sorry

end CoupledLayerCodes
