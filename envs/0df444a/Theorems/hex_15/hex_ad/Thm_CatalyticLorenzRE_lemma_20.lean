-- Prove2me | Theorems.hex_15.hex_ad.Thm_CatalyticLorenzRE_lemma_20
-- name    : CatalyticLorenzRE.lemma_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:22:15.719022+00:00
-- url     : https://prove2.me/theorems/15adebdc-5092-5273-b00d-e15009b71f14
-- title:
--   Lemma 20 — uniform approximation of h₁ − h₀ by product-difference sums supported in one compact I ⊂ (0,∞) forces 𝔾[h₀] = 𝔾[h₁]
-- statement:
--   **Lemma 20.** Under the standing hypotheses of Appendix D, let $h_0,h_1$ be admissible and $u=h_1-h_0$. If finite sums $v_n$ of the form (D.34) (each with its own pairs, coefficients and scales) satisfy $\|v_n-u\|_\infty\to0$ and $\operatorname{supp}v_n\cup\operatorname{supp}u\subseteq[a,b]$ for all $n$, with fixed $0<a<b<\infty$, then $\mathbb G[h_0]=\mathbb G[h_1]$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: standing hypotheses of Appendix D (p. 18): 𝔻 catalytically Lorenz monotone with Lorenz-continuous classical restriction, 𝔾 its curve functional (20) → explicit binders `IsCatMono D`, `LorenzCont (restr D)`, `IsRegularCurveFun G`, `Represents D G`; reason: the section preamble's assumptions as hypotheses (trap 19); a 𝔾 with these properties is determined on admissible curves, so quantifying over it is faithful
--   - encoding: 𝔾 defined on admissible curves h : [0,∞) → [0,1] → `G : (ℝ → ℝ) → ℝ`, its properties stated only for admissible inputs (`IsRegularCurveFun`); reason: only values on admissible curves enter; two admissible functions equal on [0,∞) have equal 𝔾 by pointwise monotonicity
--   - encoding: h ⊙ k for arbitrary admissible curves "by uniform classical approximation" (Definition 17) → `cprod h k γ` = the common limit of (h_{X_n} ⊙ h_{Y_n})(γ) over all approximating sequences in fixed sectors (`ProdLimit`), 0 if none; reason: the paper's definition; existence and independence of the limit are the conjuncts of `classical_product_props`, not built into the definition
--   - encoding: ‖f_n − g‖∞ → 0 → `UnifConv`: ∀ ε > 0, ∃ N, ∀ n ⩾ N, ∀ γ ⩾ 0, |f_n(γ) − g(γ)| ⩽ ε; reason: equivalent to convergence of the sup distance to 0
--   - encoding: compact interval I ⊂ (0,∞); supp f = closure of {γ ⩾ 0 : f(γ) ≠ 0} → I = Icc a b with 0 < a < b; `supp0 f`; reason: the paper's convention (p. 18)
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 20, p. 25

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 20** (arXiv:2607.01712v4, Lemma 20 and (D.46), p. 25). Under the standing hypotheses of
Appendix D, let `h₀, h₁` be admissible and `u = h₁ - h₀`. If finite sums `vₙ` of the form (D.34)
satisfy `‖vₙ - u‖∞ → 0` and `supp vₙ ∪ supp u ⊆ I` for all `n`, with one fixed compact interval
`I = [a, b] ⊂ (0, ∞)`, then `𝔾[h₀] = 𝔾[h₁]`. -/
theorem lemma_20 (D : Pair → ℝ) (G : (ℝ → ℝ) → ℝ) (hcat : IsCatMono D) (hcont : LorenzCont (restr D))
    (hG : IsRegularCurveFun G) (hrep : Represents D G)
    (h₀ h₁ : ℝ → ℝ) (h₀a : IsAdmissible h₀) (h₁a : IsAdmissible h₁)
    (m : ℕ → ℕ) (r s : (n : ℕ) → Fin (m n) → ℝ) (A C : (n : ℕ) → Fin (m n) → Pair)
    (hdata : ∀ n, IsProdDiffData (s n) (A n) (C n))
    (hconv : UnifConv (fun n => prodDiffSum (r n) (s n) (A n) (C n)) (fun γ => h₁ γ - h₀ γ))
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hsupp : ∀ n, supp0 (prodDiffSum (r n) (s n) (A n) (C n)) ∪ supp0 (fun γ => h₁ γ - h₀ γ) ⊆
      Set.Icc a b) :
    G h₀ = G h₁ := by sorry

end CatalyticLorenzRE
