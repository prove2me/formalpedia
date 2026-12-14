-- Prove2me | Theorems.hex_3c.hex_f1.Thm_CoupledLayerCodes_quotient_commute
-- name    : CoupledLayerCodes.quotient_commute
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:17.249249+00:00
-- url     : https://prove2.me/theorems/3cf154ab-6085-50db-b18a-bac8884f2c39
-- title:
--   The quotient stabilizers $\tilde s_G$ of Eq. (10) pairwise commute
-- statement:
--   Let a Pauli stabilizer code $\langle s_j\rangle$ on qubits $Q$ (not necessarily CSS, $Q$ possibly infinite) have a right $G$-symmetry: $G$ acts freely from the right on $Q$, each $g$ applies a transversal single-qubit Clifford $U_g$ with $U_gU_{g'}=U_{gg'}$, and the total action $\mathcal U_g$ maps stabilizers to stabilizers. For any choice of representatives $q=\tilde q\cdot g_q$ and any orderings defining $\tilde s_G$, $\tilde t_G$ (Eq. (10)), the quotient stabilizers commute:
--   $$\mathrm{sgn}(\tilde s_G,\tilde t_G)=\prod_{(q,q')\in S}\mathrm{sgn}(U_{g_q}\tilde s_qU_{g_q}^\dagger,U_{g_{q'}}\tilde t_{q'}U_{g_{q'}}^\dagger)=\prod_{g\in G}\mathrm{sgn}(\tilde s,\tilde t\cdot g)=1.$$
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - generalization: "G freely permutes the qubits and the supports of stabilizers" → free on the qubits; on the stabilizers only that each 𝒰_g(s_j) is again a stabilizer; reason: the proof uses only that t̃ · g is a stabilizer commuting with s̃; a free permutation of the stabilizers is a special case
--   - encoding: s̃_G, an operator on the representative qubits {q̃} → quotOp: an operator on Q supported on the representatives; reason: the same operator; the remaining qubits carry the identity
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Commutation of quotient stabilizers (Sec. V), p. 17

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient

namespace CoupledLayerCodes

/-- **Commutation of quotient stabilizers** (arXiv:2608.10069v1, Sec. V, p. 17).
Let a Pauli stabilizer code `⟨s_j⟩` on qubits `Q` have a right `G`-symmetry: `G` acts freely on the
right on `Q`, each `g` applies a transversal single-qubit Clifford `U_g` with `U_g U_{g'} = U_{gg'}`,
and the total action `𝒰_g` maps stabilizers to stabilizers. For any choice of orbit
representatives `q = q̃ · g_q`, the quotient stabilizers `s̃_G` of Eq. (10) (defined up to phase, for
any ordering) pairwise commute: `sgn(s̃_G, t̃_G) = ∏_{g ∈ G} sgn(s̃, t̃ · g) = 1`. -/
theorem quotient_commute {G Q J : Type*} [Group G] (act : Q → G → Q) (c : G → Cliff1)
    (s : J → Pauli Q) (rep : Q → Q) (elt : Q → G) (hact : IsRightAction act)
    (hfree : IsFreeRight act) (hc : IsCliffRep c) (hcomm : PairwiseCommute s)
    (hsym : ∀ j g, ∃ j', s j' = actR act c g (s j)) (hsec : IsRightSection act rep elt) :
    ∀ j j', symp (quotOp c rep elt (s j)) (quotOp c rep elt (s j')) = 0 := by sorry

end CoupledLayerCodes
