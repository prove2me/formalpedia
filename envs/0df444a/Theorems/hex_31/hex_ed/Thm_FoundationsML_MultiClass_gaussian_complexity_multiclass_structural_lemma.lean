-- Prove2me | Theorems.hex_31.hex_ed.Thm_FoundationsML_MultiClass_gaussian_complexity_multiclass_structural_lemma
-- name    : FoundationsML.MultiClass.gaussian_complexity_multiclass_structural_lemma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:51:43.580043+00:00
-- url     : https://prove2.me/theorems/31edb84d-245c-5322-80ce-3890daca1305
-- title:
--   Structural lemma for multi-class Gaussian complexity: $\mathbb E\sup\sum g_if_i(h(x_i))\le\sqrt2L_1\mathbb E\sup\sum g_{ij}h_j(x_i)+\sqrt2L_2\mathbb E\sup\sum g_ih_{r(i)}(x_i)$
-- statement:
--   This is the structural lemma of Lei, Dogan, Zhou and Kloft for Gaussian complexities of multi-class loss classes, stated for finite hypothesis classes.
--
--   Let $\{h_t:t\in T\}$ be a finite nonempty family of vector-valued hypotheses $h_t:X\to\mathbb R^c$, with components $h_{t,1},\dots,h_{t,c}$. Fix sample points $x_1,\dots,x_n\in X$ and indices $r(1),\dots,r(n)\in\{1,\dots,c\}$. Let $f_1,\dots,f_n:\mathbb R^c\to\mathbb R$ satisfy the Lipschitz condition with respect to the variant of the $\ell_2$-norm (Definition 2 of the paper), with constants $L_1,L_2\ge0$:
--   $$
--   |f_i(u)-f_i(v)|\le L_1\|u-v\|_2+L_2|u_{r(i)}-v_{r(i)}|\qquad(u,v\in\mathbb R^c).
--   $$
--   Let $g_1,\dots,g_n$ and $g_{ij}$ ($i\le n$, $j\le c$) be independent standard Gaussian variables. Then
--   $$
--   \mathbb E\max_{t}\sum_{i=1}^ng_if_i(h_t(x_i))\le\sqrt2L_1\,\mathbb E\max_t\sum_{i=1}^n\sum_{j=1}^cg_{ij}h_{t,j}(x_i)+\sqrt2L_2\,\mathbb E\max_t\sum_{i=1}^ng_ih_{t,r(i)}(x_i).
--   $$
--
--   In multi-class learning, $f_i$ is the loss at the $i$-th example as a function of the score vector, and $r(i)=y_i$ is its label. The lemma bounds the Gaussian complexity of the loss class by that of the vector-valued hypothesis class. Unlike the classical bound, which sums the complexities of the $c$ component classes, it keeps the correlation between the components. For kernel classes this yields generalization bounds with a milder dependence on the number of classes.
--
--   **Formalization Note** The Gaussian variables are the coordinates of a standard Gaussian vector indexed by $\{1,\dots,n\}\sqcup(\{1,\dots,n\}\times\{1,\dots,c\})$, and the maximum over the finite index set $T$ is `Finset.sup'`. The paper states the lemma for arbitrary classes via separable Gaussian processes; finite classes are its core case, and the comparison is made with the platform's Sudakov–Fernique inequality in place of the paper's Slepian lemma (Lemma 20).
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Definition 2 (eq. (6)) and Lemma 1 (Structural Lemma, eq. (7)), p. 9; proof in Section 6.1, p. 24

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem gaussian_complexity_multiclass_structural_lemma {X T : Type} [Fintype T] [Nonempty T] (n c : ℕ) (x : Fin n → X)
    (h : T → X → Fin c → ℝ) (f : Fin n → (Fin c → ℝ) → ℝ) (r : Fin n → Fin c) (L1 L2 : ℝ)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hf : ∀ i u v, |f i u - f i v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u (r i) - v (r i)|) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * f i (h t (x i)))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤
      Real.sqrt 2 * L1 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun t => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (x i) j)
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) +
      Real.sqrt 2 * L2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * h t (x i) (r i))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
