-- Prove2me | Theorems.hex_1f.hex_da.Thm_FoundationsML_MultiClass_gaussian_complexity_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.gaussian_complexity_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:02:36.284413+00:00
-- url     : https://prove2.me/theorems/1fda8256-587f-536b-ab6c-fb0f3c237a22
-- title:
--   Theorem 2 (eq. (37)): $A_\tau\le\frac{2\sqrt\pi}{n}[L_1\mathbb E\sup\sum_{ij}g_{ij}h_j(x_i)+L_2\mathbb E\sup\sum_ig_ih_{y_i}(x_i)]$ w.p. $1-\delta$ (measurable suprema)
-- statement:
--   This is Theorem 2 of Lei, Dogan, Zhou and Kloft, in the form of eq. (37): the data-dependent generalization bound for multi-class losses that are Lipschitz with respect to the paper's variant of the $\ell_2$-norm. It is stated under explicit measurability hypotheses on the suprema, and the Gaussian complexities are taken over finite subfamilies of the hypothesis class.
--
--   Let $\mathcal X$ be a measurable space, $c\ge1$ the number of classes, and $D$ a probability measure on $\mathcal Z=\mathcal X\times\{1,\dots,c\}$; let $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$ with $n\ge1$. Let $H$ be a nonempty set of score functions $h:\mathcal X\to\mathbb R^c$ and $\Psi_y:\mathbb R^c\to\mathbb R$ a family of loss functions with the following properties.
--
--   1. **Lipschitz continuity (Definition 2).** For constants $L_1,L_2\ge0$ and all $y$, $u$, $v$,
--   $$
--   |\Psi_y(u)-\Psi_y(v)|\le L_1\|u-v\|_2+L_2|u_y-v_y| .
--   $$
--   2. **Boundedness and measurability.** Each loss $(x,y)\mapsto\Psi_y(h(x))$, $h\in H$, is measurable with values in $[0,B_\Psi]$, $B_\Psi>0$.
--   3. **Measurable suprema.** The suprema over $H$ of the empirical deviation, of the ghost-sample difference, and of the Rademacher sums of the losses are measurable functions of the samples.
--
--   Let $g_i,g_{ij}$ ($i\le n$, $j\le c$) be independent standard Gaussian variables. Let $M(S)$ be a number such that, for every finite family $h_1,\dots,h_m\in H$,
--   $$
--   L_1\,\mathbb E_g\max_{t}\sum_{i=1}^n\sum_{j=1}^cg_{ij}h_{t,j}(x_i)+L_2\,\mathbb E_g\max_t\sum_{i=1}^ng_ih_{t,y_i}(x_i)\le M(S).
--   $$
--   Then for $0<\delta<1$, with probability at least $1-\delta$ over $S$, every $h\in H$ satisfies
--   $$
--   \mathbb E_{(x,y)\sim D}\Psi_y(h(x))-\frac1n\sum_{i=1}^n\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{2\sqrt\pi}{n}M(S).
--   $$
--   The left-hand side, maximized over $h$, is the quantity $A_\tau$ of eq. (5).
--
--   This is the main tool behind the Gaussian-complexity bounds of the paper. With $M(S)$ estimated for $\ell_p$-norm and Schatten-norm constraints (Corollaries 3 and 4, and the platform theorems for Corollaries 11–17), it yields the generalization bounds for concrete multi-class SVMs, where the dependence on $c$ enters only through the Gaussian processes on the right.
--
--   **Formalization Note** The measurability hypotheses replace the paper's implicit assumption that the relevant suprema are random variables. They are those of the platform theorem `rademacher_bound_empirical_measurable_suprema`, which provides eq. (36). Finite families are indexed by an arbitrary finite nonempty type, and $\max_t$ is `Finset.univ.sup'`. The Gaussian vector is indexed by $\{1..n\}\sqcup(\{1..n\}\times\{1..c\})$, as in the platform theorem for Lemma 1.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.3, Theorem 2, p. 10, with A_tau as in eq. (5), p. 9; proof in Section 6.1 (Proof of Theorem 2), eqs. (36)-(37), p. 25

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
theorem gaussian_complexity_data_dependent_bound_measurable {X : Type} [MeasurableSpace X] {n c : ℕ} (hn : 1 ≤ n)
    (D : Measure (X × Fin c)) [IsProbabilityMeasure D]
    (H : Set (X → Fin c → ℝ)) (hH : H.Nonempty) (Ψ : Fin c → (Fin c → ℝ) → ℝ)
    (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) (hb : ∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ)
    (hm : ∀ h ∈ H, Measurable (fun z : X × Fin c => Ψ z.2 (h z.1)))
    (hΦ : Measurable (fun S : Fin n → X × Fin c =>
      sSup ((fun h : X → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)))
    (hghost : Measurable (fun W : (Fin n → X × Fin c) × (Fin n → X × Fin c) =>
      sSup ((fun h : X → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)))
    (hrad : ∀ σ : Fin n → Bool, Measurable (fun S : Fin n → X × Fin c =>
      sSup ((fun h : X → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H)))
    (M : (Fin n → X × Fin c) → ℝ)
    (hM : ∀ (S : Fin n → X × Fin c) (T : Type) [Fintype T] [Nonempty T] (h : T → X → Fin c → ℝ),
      (∀ t, h t ∈ H) →
      L1 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ∑ j, ω (Sum.inr (i, j)) * h t (S i).1 j)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) +
      L2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun t => ∑ i, ω (Sum.inl i) * h t (S i).1 (S i).2)
          ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1) ≤ M S)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → X × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Real.sqrt Real.pi / n * M S}).toReal := by sorry

end FoundationsML.MultiClass
