-- Prove2me | Theorems.hex_41.hex_0b.Thm_QRandSelfRed_lemma_4_5
-- name    : QRandSelfRed.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:24.642742+00:00
-- url     : https://prove2.me/theorems/410b75f3-d05b-5cc6-93a7-00111ba2090b
-- title:
--   Lemma 4.5 — on the good-list event a minimal bad node lies outside W_G and gives a certified new direction
-- statement:
--   Let $V$ be any subspace, $G$ certified, and $\Omega$ a table for $G$ such that for every node $u$ of $\mathcal T_x$ (block size $b\ge1$), $v_u\in W_G\Rightarrow Mv_u\in\mathcal L_{G,\Omega}(v_u)$. Let $u$ be a minimal bad node for the selected values $y_u=\mathrm{Select}(v_u,\mathcal L_{G,\Omega}(v_u))$. (a) If $u$ is internal with children $u0,u1$, then $v_u\notin W_G$, $y_{u0}+y_{u1}=Mv_u$, appending $(v_u,y_{u0}+y_{u1})$ to $G$ keeps it certified, and $\dim W_G$ increases by at least one. (b) If $u$ is a leaf, then $v_u\notin W_G$ and $\mathrm{wt}(v_u)\le b$ (the precondition of Extract), and for every $z\notin W_G$, appending $(z,Mz)$ keeps $G$ certified and increases $\dim W_G$ by exactly one.
--
--   Differences from the source:
--   - generalization: the hidden BR subspace V → every subspace V; reason: the proof uses no property of V
--   - reading: (b) "Hence Extract(v_u, G) satisfies the precondition and outputs (z, Mz). Adding this pair to G increases the quotient dimension by one." → v_u ∉ W_G and wt(v_u) ≤ b, and appending any (z, Mz) with z ∉ W_G keeps G certified and raises dim W_G by exactly one; reason: Section 4.2 assumes Extract here; that Extract outputs such a pair is Lemma 4.8
--   - encoding: quotient dimension → dim W_G = finrank (V + span{g : (g, h) ∈ G}); reason: the codimension of V is fixed, so increases agree
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 4.5, p. 22

import Definitions.hex_b5.hex_39.Def_QRandSelfRed_Tree

namespace QRandSelfRed

open Matrix

/-- **Lemma 4.5** (arXiv:2609.39823v1, Lemma 4.5, p. 22). "Assume `G` is certified, and assume
`Ω` is a good randomness table, in the following sense (we often call this the good-list event).
For every `u ∈ Nodes(𝒯_x)`, we have `v_u ∈ W_G ⟹ Mv_u ∈ ℒ_{G,Ω}(v_u)`. Under these conditions,
let `u` be a minimal bad node. Then: (a) If `u` is internal with children `u0, u1`, then
`v_u ∉ W_G` and `y_{u0} + y_{u1} = Mv_u`. Thus, appending `(v_u, y_{u0} + y_{u1})` to `G` keeps
`G` certified and increases the quotient dimension by at least one. (b) If `u` is a leaf, then
`v_u ∉ W_G`. Hence `Extract(v_u, G)` satisfies the precondition and outputs `(z, Mz)`. Adding
this pair to `G` increases the quotient dimension by one."

For every subspace `V` (`W_G = V + span{g}`, quotient dimension `dim W_G`), selected values
`y_u = Select(v_u, ℒ_{G,Ω}(v_u))`. Part (b) is stated as: `v_u ∉ W_G` and `wt(v_u) ≤ b` (the
precondition of `Extract`), and appending any certified pair `(z, Mz)` with `z ∉ W_G` keeps `G`
certified and increases `dim W_G` by exactly one (that `Extract` outputs such a pair is
Lemma 4.8). -/
theorem lemma_4_5 {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n t R : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽))
    (V : Submodule 𝔽 (Fin n → 𝔽)) (x : Fin n → 𝔽) (b : ℕ) (hb : 1 ≤ b)
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (Ω : Table 𝔽 n G.length t R)
    (hG : Certified M G)
    (hgood : ∀ u : Node (treeHeight n b), nodeVec x b u ∈ WG V G →
      M *ᵥ nodeVec x b u ∈ candList O G Ω (nodeVec x b u))
    (u : Node (treeHeight n b)) (hu : IsMinimalBad M x b (selLabel M O G Ω x b) u) :
    (∀ hi : (u.1 : ℕ) < treeHeight n b,
      nodeVec x b u ∉ WG V G ∧
      selLabel M O G Ω x b (u.child hi false) + selLabel M O G Ω x b (u.child hi true) =
        M *ᵥ nodeVec x b u ∧
      Certified M (G ++ [(nodeVec x b u,
        selLabel M O G Ω x b (u.child hi false) + selLabel M O G Ω x b (u.child hi true))]) ∧
      Module.finrank 𝔽 (WG V G) + 1 ≤
        Module.finrank 𝔽 (WG V (G ++ [(nodeVec x b u,
          selLabel M O G Ω x b (u.child hi false) + selLabel M O G Ω x b (u.child hi true))]))) ∧
    (u.IsLeaf →
      nodeVec x b u ∉ WG V G ∧ wt (nodeVec x b u) ≤ b ∧
      ∀ z : Fin n → 𝔽, z ∉ WG V G →
        Certified M (G ++ [(z, M *ᵥ z)]) ∧
        Module.finrank 𝔽 (WG V (G ++ [(z, M *ᵥ z)])) = Module.finrank 𝔽 (WG V G) + 1) := by sorry
