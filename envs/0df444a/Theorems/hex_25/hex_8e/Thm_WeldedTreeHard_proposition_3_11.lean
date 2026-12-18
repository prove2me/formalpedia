-- Prove2me | Theorems.hex_25.hex_8e.Thm_WeldedTreeHard_proposition_3_11
-- name    : WeldedTreeHard.proposition_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:39:18.603766+00:00
-- url     : https://prove2.me/theorems/258e20f7-82d8-5bdf-83cc-9e0f4c11a8a0
-- title:
--   Proposition 3.11 — O^wt_∘ with |0,0⟩_Z returns Z to |0,0⟩_Z and acts as O^(wt)_σ
-- statement:
--   For every even $n$, welded tree with a proper coloring, $\sigma=(\sigma_{label},\sigma_{edg})$ with $\sigma_{label}(0)=0$ and $\sigma_{edg}$ color-preserving, and every query basis state $|l,\alpha,a\rangle$: $O^{wt}_\circ(|l,\alpha,a\rangle|0,0\rangle_Z)=(O^{(wt)}_\sigma|l,\alpha,a\rangle)|0,0\rangle_Z$.
--
--   Differences from the source:
--   - reading: "returns it to |0,0⟩_Z and behaves like O(wt)" → equality O^wt_∘(|l, α, a⟩|0,0⟩_Z) = (O^(wt)_σ|l, α, a⟩)|0,0⟩_Z on every query basis state, for every σ in the support; reason: the computation displayed in the proof (p. 22)
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: Z = (v, f) with ⊥ encoded by 0 and edge indices by nonzero strings → two (2n+1)-bit strings; edge j of a class written as j + 1 (published ZReg/encEdge); reason: the encoding of p. 21
--   - encoding: labels l ∈ [0, M] in the query registers and the answer l' ⊕ F(l, α) → (2n+1)-bit strings (published oracleFn/QReg); strings encoding a number > M are answered by the identity; reason: the XOR needs a bit-string encoding; on labels in [0, M] the oracle is unchanged
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Proposition 3.11, p. 22

import Mathlib
import Definitions.hex_2e.hex_67.Def_WeldedTreeHard_Circ
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Proposition 3.11** (Miloschewsky–Podder, arXiv:2609.20651v1, Proposition 3.11, p. 22). Running the oracle
`O^{wt}_∘` with the intermediate register `|0, 0⟩_Z` returns it to `|0, 0⟩_Z` and behaves like `O(wt)`.

**Formalization Note.** For every `σ = (σ_label, σ_edg)` in the support of the paper's distribution
(`σ_label(0) = 0`, `σ_edg` color-preserving; published `prodSupport`) and every query basis state
`|l, α, a⟩`: `O^{wt}_∘ (|l, α, a⟩ |0, 0⟩_Z) = (O^{(wt)}_σ |l, α, a⟩) |0, 0⟩_Z`, with the conventions of p. 22.
`n` even, any valid welded tree, `l = n/2`. -/
theorem proposition_3_11 (n : ℕ) (hn : Even n) (G : WeldedInstance n) (hG : G.IsValid)
    (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges) (hσ : σ ∈ G.prodSupport (n / 2))
    (p : QReg n) :
    oCirc (n / 2) G σ (WeldedPath.ket (p, ((0 : Qubits (2 * n + 1)), (0 : Qubits (2 * n + 1))))) =
      ketTensor (act (xorOracle (G.oracleFn (n / 2) σ)) (WeldedPath.ket p))
        (WeldedPath.ket ((0 : Qubits (2 * n + 1)), (0 : Qubits (2 * n + 1)))) := by sorry

end WeldedTreeHard
