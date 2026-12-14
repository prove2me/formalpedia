-- Prove2me | Theorems.hex_31.hex_b4.Thm_QRandSelfRed_observation_4_4
-- name    : QRandSelfRed.observation_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:23.429996+00:00
-- url     : https://prove2.me/theorems/31b4cb77-4846-57f8-8f4a-37983a9dbb31
-- title:
--   Observation 4.4 — a subtree without bad nodes has y_u = Mv_u; no bad node at all gives y_root = Mx
-- statement:
--   For every $M$, $x\in\mathbb F^n$, block size $b\ge1$ and labels $y_u$ on the nodes of the consistency tree $\mathcal T_x$: if no node in the subtree rooted at $u$ is bad (Definition 4.3: a leaf with $y_u\ne Mv_u$, an internal node with $y_u\ne y_{u0}+y_{u1}$), then $y_u=Mv_u$; in particular, if no node of the tree is bad, then $y_{\rm root}=Mx$.
--
--   Differences from the source:
--   - generalization: the selected values y_u = Select(v_u, ℒ_{G,Ω}(v_u)) and b ∈ [n] → arbitrary labels y and every b ≥ 1; reason: the proof never uses how the labels are chosen nor b ≤ n; the paper's labels are one choice
--   - encoding: nodes u ∈ {0,1}^{≤h} of the padded balanced tree → pairs (d, i), d ≤ h, i < 2^d, with h = ⌈log₂⌈n/b⌉⌉ and v_u the restriction of x to the coordinates covered by u; reason: the string u read in binary; same tree
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Observation 4.4, p. 22

import Definitions.hex_b5.hex_39.Def_QRandSelfRed_Tree

namespace QRandSelfRed

open Matrix

/-- **Observation 4.4** (arXiv:2609.39823v1, Observation 4.4, p. 22). "If the subtree rooted at
`u` contains no bad node, then `y_u = Mv_u`. In particular, if the whole tree has no bad node,
then `y_r = Mx`."

For the consistency tree of `x` with block size `b ≥ 1` and arbitrary node labels `y` (the
selected values are one choice), with bad nodes as in Definition 4.3. -/
theorem observation_4_4 {𝔽 : Type} [Field 𝔽] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝔽)
    (x : Fin n → 𝔽) (b : ℕ) (hb : 1 ≤ b) (y : Node (treeHeight n b) → Fin n → 𝔽) :
    (∀ u : Node (treeHeight n b),
      (∀ u' : Node (treeHeight n b), (u' = u ∨ u'.IsProperDesc u) → ¬ IsBad M x b y u') →
        y u = M *ᵥ nodeVec x b u) ∧
    ((∀ u : Node (treeHeight n b), ¬ IsBad M x b y u) →
      y (Node.root (treeHeight n b)) = M *ᵥ x) := by sorry
