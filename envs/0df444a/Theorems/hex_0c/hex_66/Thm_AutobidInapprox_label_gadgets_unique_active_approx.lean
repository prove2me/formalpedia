-- Prove2me | Theorems.hex_0c.hex_66.Thm_AutobidInapprox_label_gadgets_unique_active_approx
-- name    : AutobidInapprox.label_gadgets_unique_active_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:46.077021+00:00
-- url     : https://prove2.me/theorems/0c664009-3487-5c9d-a737-de3704155553
-- title:
--   At most one active label per vertex under $\beta$-approximate equilibria: $\sum_\sigma z_{u,\sigma}\le 1$
-- statement:
--   In the proof of Theorem 3.10 the paper sets $z_{u,\sigma}=\mathbf 1\{m_{u,\sigma}=M\}$ and notes that, by Lemma 3.6, $\sum_{\sigma\in\Sigma}z_{u,\sigma}\le1$ in any autobidding equilibrium: each vertex receives at most one label. This theorem is that step for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7).
--
--   Let $\Sigma$ be a finite set of labels with $|\Sigma|\ge2$, $d\in\mathbb N$, $\eta>0$, $M\ge1$, $K>0$ and $0\le\beta<1$. Consider $d$ label assignment gadgets (5) side by side: autobidders $(k,\sigma)$, items $(k,j)$, and each autobidder values only the items of its own gadget, as in (5). Let $\theta$ be an activation threshold exceeding both bounds of Lemma 3.6 under Definition 2.5:
--
--   $$
--   M|\Sigma|+K<(1-\beta)^2(|\Sigma|+K)\,\theta,\qquad M|\Sigma|+K<(1-\beta)K\,\theta .
--   $$
--
--   Then in every $\beta$-approximate autobidding equilibrium $(m,x)$ and every gadget $k$, at most one label is active:
--
--   $$
--   \theta\le m_{(k,\sigma_1)}\ \text{ and }\ \theta\le m_{(k,\sigma_2)}\quad\Longrightarrow\quad\sigma_1=\sigma_2 .
--   $$
--
--   Equivalently, with $z_{k,\sigma}=\mathbf 1\{m_{(k,\sigma)}\ge\theta\}$ we have $\sum_\sigma z_{k,\sigma}\le1$. For $K\gg M|\Sigma|$ and small $\beta$ the threshold can be any constant $\theta>1$, for instance $\theta=2$.
--
--   **Formalization Note** The side-by-side instance is `labelGadgets d L η M K`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 3.10 in Section A.2 (p. 28: 'by Lemma 3.6, sum_sigma z_{u,sigma} <= 1 in any autobidding equilibrium'), Lemma 3.6 (p. 12), Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **At most one active label per vertex, for approximate equilibria** (arXiv:2602.09110v1,
p. 28, proof of Theorem 3.10: "by Lemma 3.6, `Σ_{σ∈Σ} z_{u,σ} ≤ 1` in any autobidding
equilibrium", with Definition 2.5 per Remark 2.7). Let `(m, x)` be a `β`-approximate autobidding
equilibrium (`0 ≤ β < 1`) of `d` label assignment gadgets (5) side by side with `η > 0`, `M ≥ 1`,
`K > 0`, `|L| ≥ 2`, and let the activation threshold `θ` exceed both bounds of Lemma 3.6:
`M|L| + K < (1 − β)²(|L| + K) θ` and `M|L| + K < (1 − β) K θ`. Then in every gadget `k` at most one
label `σ` has `m_{(k,σ)} ≥ θ`. -/
theorem label_gadgets_unique_active_approx (d : ℕ) {L : Type} [Fintype L] (η M K β θ : ℝ)
    (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hL : 2 ≤ Fintype.card L)
    (hθ1 : M * Fintype.card L + K < (1 - β) ^ 2 * (Fintype.card L + K) * θ)
    (hθ2 : M * Fintype.card L + K < (1 - β) * K * θ)
    (m : Fin d × L → ℝ) (x : Fin d × L → Fin d × Option L → ℝ)
    (h : (labelGadgets d L η M K).IsApproxEquilibrium β m x) (k : Fin d) (σ₁ σ₂ : L)
    (h₁ : θ ≤ m (k, σ₁)) (h₂ : θ ≤ m (k, σ₂)) : σ₁ = σ₂ := by
  sorry

end AutobidInapprox
