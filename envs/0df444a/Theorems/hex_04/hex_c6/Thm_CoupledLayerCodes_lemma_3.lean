-- Prove2me | Theorems.hex_04.hex_c6.Thm_CoupledLayerCodes_lemma_3
-- name    : CoupledLayerCodes.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:51.404566+00:00
-- url     : https://prove2.me/theorems/04c6a84d-1c9a-5ea6-9831-debf286de039
-- title:
--   Lemma 3 — overlap of $A(q_1,\tilde f)$ and $A(q_1',\tilde f)$ for single-Pauli excitations
-- statement:
--   **Lemma 3.** Let $G$ act freely from the right on $Q_1$ and from the left on $Q_2$, with onsite Cliffords $U_gU_h=U_{gh}$ and representatives $q_2=g_{q_2}\cdot\tilde q_2$, and take single-Pauli excitations $\mathcal E^{(\tilde f)}=\{P_{q_1}\mid q_1\in Q_1\}$ for a non-identity single-qubit Pauli $P$. The supports of $A(q_1,\tilde f)$ and $A(q_1',\tilde f)$ overlap in the layers $\tilde q_2$ if and only if there exists a unique $g\in G$ such that $q_1'=q_1\cdot g$ and $\mathrm{Supp}(\tilde f)\cap\mathrm{Supp}(\mathcal U_g(\tilde f))\ne\emptyset$.
--
--   Differences from the source:
--   - reading: "the supports of A(q₁, f̃) and A(q₁′, f̃) overlap in layers q̃₂" → the layer parts ∏_{q₂∈f̃} 𝒰_{g_{q₂}}(P^{(q̃₂)}_{q₁}) of the two operators have intersecting supports; reason: the auxiliary parts are not "in layers"
--   - generalization: P "the Pauli operator of type ty(f̃)"; f̃ a stabilizer of ℱ → P any non-identity single-qubit Pauli; f̃ any Pauli operator on Q₂; reason: the lemma only uses that P ≠ 1 and the support of f̃; the paper's case is a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Lemma 3, p. 37

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical

namespace CoupledLayerCodes

/-- **Lemma 3** (arXiv:2608.10069v1, Appendix C, pp. 37–38). For single-Pauli excitations
`ℰ^{(f̃)} = {P_{q₁} | q₁ ∈ Q₁}` (`P` a non-identity single-qubit Pauli): the supports of
`A(q₁, f̃)` and `A(q₁', f̃)` overlap in the layers `q̃₂` if and only if there exists a unique `g ∈ G`
such that `q₁' = q₁ · g` and `Supp(f̃) ∩ Supp(𝒰_g(f̃)) ≠ ∅`. -/
theorem lemma_3 {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (P : PauliType) (F : Pauli Q2) (q1 q1' : Q1) :
    ((layerA act1 c rep2 elt2 (pauliAt P q1) F).support ∩
        (layerA act1 c rep2 elt2 (pauliAt P q1') F).support).Nonempty ↔
      ∃! g : G, q1' = act1 q1 g ∧ (F.support ∩ (actL act2 c g F).support).Nonempty := by sorry

end CoupledLayerCodes
