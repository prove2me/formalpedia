-- Prove2me | Theorems.hex_2d.hex_51.Thm_CatalyticLorenzRE_lemma_19
-- name    : CatalyticLorenzRE.lemma_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:22.435279+00:00
-- url     : https://prove2.me/theorems/2d514fb5-4638-5c32-b0cc-060eb69723ee
-- title:
--   Lemma 19 — h₁ − h₀ ⩾ (⩽, =) a finite sum of rescaled product differences orders 𝔾
-- statement:
--   **Lemma 19.** Under the standing hypotheses of Appendix D (as in Lemma 18), let $h_0,h_1$ be admissible and $v(\gamma)=\sum_{j=1}^mr_j\Delta_{A_j,C_j}(\gamma/s_j)$ with pairs $A_j,C_j$ (support condition, any dimensions), $r_j\in\mathbb R$, $s_j>0$, $\Delta_{A,C}=h_{A\otimes C}-h_A\odot h_C$. If $h_1-h_0\ge v$ on $[0,\infty)$ then $\mathbb G[h_1]\ge\mathbb G[h_0]$; if $h_1-h_0\le v$ then $\mathbb G[h_1]\le\mathbb G[h_0]$; if $h_1-h_0=v$ then $\mathbb G[h_1]=\mathbb G[h_0]$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: standing hypotheses of Appendix D (p. 18): 𝔻 catalytically Lorenz monotone with Lorenz-continuous classical restriction, 𝔾 its curve functional (20) → explicit binders `IsCatMono D`, `LorenzCont (restr D)`, `IsRegularCurveFun G`, `Represents D G`; reason: the section preamble's assumptions as hypotheses (trap 19); a 𝔾 with these properties is determined on admissible curves, so quantifying over it is faithful
--   - encoding: 𝔾 defined on admissible curves h : [0,∞) → [0,1] → `G : (ℝ → ℝ) → ℝ`, its properties stated only for admissible inputs (`IsRegularCurveFun`); reason: only values on admissible curves enter; two admissible functions equal on [0,∞) have equal 𝔾 by pointwise monotonicity
--   - encoding: h ⊙ k for arbitrary admissible curves "by uniform classical approximation" (Definition 17) → `cprod h k γ` = the common limit of (h_{X_n} ⊙ h_{Y_n})(γ) over all approximating sequences in fixed sectors (`ProdLimit`), 0 if none; reason: the paper's definition; existence and independence of the limit are the conjuncts of `classical_product_props`, not built into the definition
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 19, p. 23

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 19** (arXiv:2607.01712v4, Lemma 19 and (D.34), p. 23). Under the standing hypotheses of
Appendix D, let `h₀, h₁` be admissible and `v(γ) = ∑ⱼ rⱼ Δ_{Aⱼ,Cⱼ}(γ/sⱼ)` with `rⱼ ∈ ℝ`,
`sⱼ > 0`. If `h₁ - h₀ ⩾ v` pointwise then `𝔾[h₁] ⩾ 𝔾[h₀]`; if `h₁ - h₀ ⩽ v` the conclusion is
reversed; if `h₁ - h₀ = v` then `𝔾[h₁] = 𝔾[h₀]`. -/
theorem lemma_19 (D : Pair → ℝ) (G : (ℝ → ℝ) → ℝ) (hcat : IsCatMono D) (hcont : LorenzCont (restr D))
    (hG : IsRegularCurveFun G) (hrep : Represents D G)
    (h₀ h₁ : ℝ → ℝ) (h₀a : IsAdmissible h₀) (h₁a : IsAdmissible h₁)
    (m : ℕ) (r s : Fin m → ℝ) (A C : Fin m → Pair) (hdata : IsProdDiffData s A C) :
    ((∀ γ : ℝ, 0 ≤ γ → prodDiffSum r s A C γ ≤ h₁ γ - h₀ γ) → G h₀ ≤ G h₁) ∧
    ((∀ γ : ℝ, 0 ≤ γ → h₁ γ - h₀ γ ≤ prodDiffSum r s A C γ) → G h₁ ≤ G h₀) ∧
    ((∀ γ : ℝ, 0 ≤ γ → h₁ γ - h₀ γ = prodDiffSum r s A C γ) → G h₁ = G h₀) := by sorry

end CatalyticLorenzRE
