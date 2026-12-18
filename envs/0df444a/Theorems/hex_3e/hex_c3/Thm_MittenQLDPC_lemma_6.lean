-- Prove2me | Theorems.hex_3e.hex_c3.Thm_MittenQLDPC_lemma_6
-- name    : MittenQLDPC.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:55.800784+00:00
-- url     : https://prove2.me/theorems/3ec36f6a-66a7-54cb-bfb4-9b182ff66a16
-- title:
--   Lemma 6 — after cleaning, stabilizers cannot push the weight below $d(\mathrm{LP}(A,B))$, resp. $d_{\rm rep}$
-- statement:
--   In the setting of Lemma 5: if $\bar X_\star$ is a nontrivial logical $X$ operator of $\mathrm{Merge}_{II}$ supported only on $\mathrm{LP}(A,B)$, then $\operatorname{wt}(\bar X_\star+s)\ge d(\mathrm{LP}(A,B))$ for every $X$ stabilizer $s$ of $\mathrm{Merge}_{II}$; if $\bar Z_\star$ is a nontrivial logical $Z$ operator of $\mathrm{Merge}_I$ supported only on $\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B)$, then $\operatorname{wt}(\bar Z_\star+s)\ge d_Z(\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B))$ for every $Z$ stabilizer $s$ of $\mathrm{Merge}_I$, and $d_Z(\mathrm{LP}(\mathrm{Rep}(d_{\rm rep}),B))=d_{\rm rep}$.
--
--   Differences from the source:
--   - encoding: a mitten code (Definition 4) → IsMittenCode a₀ a₁ b₀ b₁: canonical form (1) with pairwise distinct group elements in each entry (check weight 9), L(a₁) and R(b₁) invertible, G non-abelian; code LP(row2 a₀ a₁, row2 b₀ b₁); reason: this is Definition 4; the 20% rate is a consequence of the full-rank condition (Theorems 1, 4), not an extra hypothesis
--   - reading: η_I, η_II have e "in the two columns corresponding to the marked information bits" (p. 53, Figure 6) → η has e at the first column of Rep(d_rep) and at the first column of the 1×2 factor (b₀ resp. a₀, the free column carrying the canonical logicals of Theorem 1), 0 elsewhere; reason: Figure 6 hatches the a₀/b₀ bit and the Rep bit where the logical indicator sits; the canonical X̄ (resp. Z̄) logicals live on these columns (Theorem 1, proof of Lemma 5); for Rep(d) the first and the last column are exchanged by the reversal symmetry of Rep(d), so either choice gives an equivalent code
--   - encoding: "supported only on the processor code LP(A,B)" / "on the magic port LP(Rep(d_rep),B)" → the qubit subsets IsProcessorQubitII (first-block rows of A's columns and the second-block row of A in Merge_II) and IsPortQubitI (first-block columns of B and the second-block column of B's row in Merge_I); reason: these are exactly the qubits of the component codes inside the merged LP codes (Appendix E.2)
--   - encoding: Rep(d_rep), d_rep a positive integer (the paper uses odd d_rep ≥ 3 but no statement restricts it) → d : ℕ with 1 ≤ d; Rep(1) is the empty 0×1 check matrix; reason: Rep(d) is undefined at d = 0; every d_rep the paper allows is covered
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
-- source:
--   arXiv:2607.28795v2, Lemma 6, p. 55

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 6** (Weight bound after cleaning, arXiv:2607.28795v2, p. 55). In the setting of Lemma 5:
if `X̄⋆` is a nontrivial logical `X` operator of `Merge_II` (in `ker H_Z ∖ rowspace H_X`) supported
only on `LP(A, B)`, then `wt(X̄⋆ + s) ≥ d(LP(A, B))` for every `X` stabilizer `s` of `Merge_II`; if
`Z̄⋆` is a nontrivial logical `Z` operator of `Merge_I` supported only on `LP(Rep(d_rep), B)`, then
`wt(Z̄⋆ + s) ≥ d_Z(LP(Rep(d_rep), B)) = d_rep` for every `Z` stabilizer `s` of `Merge_I`. -/
theorem lemma_6 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (hM : IsMittenCode a₀ a₁ b₀ b₁) (d : ℕ) (hd : 1 ≤ d) :
    (∀ x, IsXLogical (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁))
        (lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) x →
      (∀ q, ¬ IsProcessorQubitII q → x q = 0) →
      ∀ s ∈ rowSpace (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)),
        lpD (row2 a₀ a₁) (row2 b₀ b₁) ≤ (hammingNorm (x + s) : ℕ∞)) ∧
    (∀ z, IsZLogical (lpHX (repMat d) (mergeFactor d (row2 b₀ b₁)))
        (lpHZ (repMat d) (mergeFactor d (row2 b₀ b₁))) z →
      (∀ q, ¬ IsPortQubitI q → z q = 0) →
      ∀ s ∈ rowSpace (lpHZ (repMat d) (mergeFactor d (row2 b₀ b₁))),
        lpDZ (repMat d) (row2 b₀ b₁) ≤ (hammingNorm (z + s) : ℕ∞)) ∧
    lpDZ (repMat d) (row2 b₀ b₁) = (d : ℕ∞) := by sorry

end MittenQLDPC
