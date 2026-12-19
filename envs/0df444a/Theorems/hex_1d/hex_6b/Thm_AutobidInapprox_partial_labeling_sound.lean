-- Prove2me | Theorems.hex_1d.hex_6b.Thm_AutobidInapprox_partial_labeling_sound
-- name    : AutobidInapprox.partial_labeling_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:25:32.913622+00:00
-- url     : https://prove2.me/theorems/1d6bc51c-a6bb-5e76-9b9d-ff517aeb301c
-- title:
--   Partial labelings (at most one label per vertex) obey label-cover soundness
-- statement:
--   This is the combinatorial soundness step in the proof of [Theorem 3.10](p2m:theorem/c19d6288-bcf3-56fb-a2b5-486e3131c4e4) (Section A.2). There, $z_{u,\sigma}=\mathbb 1\{m_{u,\sigma}=M\}$ records which labels the label assignment gadget at vertex $u$ activates. Lemma 3.6 guarantees $\sum_\sigma z_{u,\sigma}\le1$, and the revenue of an equilibrium is governed by
--
--   $$\sum_{e=(u,v)\in E}\ \bigvee_{\sigma\in\Sigma}\bigl(z_{u,\sigma}\wedge z_{v,\Pi_e(\sigma)}\bigr).$$
--
--   The lemma states that this quantity obeys the same soundness bound as genuine labelings.
--
--   Let $(G,\Sigma,\Pi)$ be a label cover instance with left vertices $V_1$, right vertices $V_2$ and edges $E$ (Definition 3.1). Suppose every labeling $\ell:V_1\cup V_2\to\Sigma$ satisfies at most a $\delta$ fraction of the edge constraints, for some $\delta\ge0$. Let $z_{u,\sigma}\in\{0,1\}$ select at most one label at every vertex, that is $\sum_{\sigma}z_{u,\sigma}\le1$ for all $u\in V_1\cup V_2$. Then
--
--   $$\Bigl|\Bigl\{e=(u,v)\in E:\ \bigvee_{\sigma\in\Sigma}\bigl(z_{u,\sigma}\wedge z_{v,\Pi_e(\sigma)}\bigr)\Bigr\}\Bigr|\ \le\ \delta\,|E|.$$
--
--   A partial labeling is no better than a full one: completing it arbitrarily keeps every edge it already satisfies. Hence the equilibrium revenue (7) is at most $3\delta|E|$ in the soundness case.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.2 (p. 28), proof of Theorem 3.10: 'We conclude that, in equilibrium, sum_e OR_sigma 1(m_{e,sigma}=M) = sum_e OR_sigma (z_{u,sigma} AND z_{v,Pi_e(sigma)}) subject to sum_sigma z_{u,sigma} <= 1'

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Partial labelings obey label-cover soundness** (arXiv:2602.09110v1, proof of Theorem 3.10,
p. 28). Let `z_{u,σ} ∈ {0,1}` mark the labels selected at each vertex, with at most one label per
vertex (`Σ_σ z_{u,σ} ≤ 1`, from Lemma 3.6). If every labeling satisfies at most a `δ ≥ 0` fraction
of the edges, then the number of edges `e = (u, v)` with `⋁_σ (z_{u,σ} ∧ z_{v,Π_e(σ)})` is at most
`δ|E|`. -/
theorem partial_labeling_sound (L : LabelCover) (δ : ℝ) (hδ : 0 ≤ δ) (hL : L.AtMostSat δ)
    (z₁ : Fin L.a → Fin L.s → Prop) (z₂ : Fin L.b → Fin L.s → Prop)
    (h₁ : ∀ u σ σ', z₁ u σ → z₁ u σ' → σ = σ') (h₂ : ∀ v σ σ', z₂ v σ → z₂ v σ' → σ = σ') :
    ((Finset.univ.filter
      (fun e => ∃ σ, z₁ (L.edge e).1 σ ∧ z₂ (L.edge e).2 (L.proj e σ))).card : ℝ) ≤ δ * L.m := by
  sorry
end AutobidInapprox
