-- Prove2me | Theorems.hex_3b.hex_4f.Thm_FoundationsML_MultiClass_schatten_norm_mcsvm_gaussian_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.schatten_norm_mcsvm_gaussian_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:30:32.405517+00:00
-- url     : https://prove2.me/theorems/3b4f505d-fa66-523c-a1f2-f29d31668f06
-- title:
--   Corollary 4 via Frobenius ball: $A_{S_p}\le\frac{2\sqrt\pi\Lambda}{n}[\sum_i\|x_i\|_2^2]^{1/2}\kappa_p(L_1\sqrt c+L_2)$ w.p. $1-\delta$
-- statement:
--   This is a version of Corollary 4 of Lei, Dogan, Zhou and Kloft: the Gaussian-complexity generalization bound for Schatten-$p$ norm regularized multi-class predictors. It is stated under explicit measurability hypotheses. For $p>2$ it improves the printed constant $2^{5/4}\pi/\sqrt e\approx4.53$ to $2\sqrt\pi\approx3.54$.
--
--   Let $d,c,n\ge1$, $p\ge1$, $\Lambda\ge0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$ with sample $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. Identify $w=(w_1,\dots,w_c)$, $w_j\in\mathbb R^d$, with the matrix $W\in\mathbb R^{d\times c}$ whose columns are the $w_j$. The hypothesis space is
--   $$
--   H_{S_p,\Lambda}=\{h_W(x)=(\langle w_j,x\rangle)_{j=1}^c:\ \|W\|_{S_p}\le\Lambda\},\qquad\|W\|_{S_p}=\Big(\sum_k\lambda_k(W^\top W)^{p/2}\Big)^{1/p}.
--   $$
--   Let $\Psi_y$ be Lipschitz with respect to the paper's variant of the $\ell_2$-norm with constants $L_1,L_2\ge0$, i.e. $|\Psi_y(u)-\Psi_y(v)|\le L_1\|u-v\|_2+L_2|u_y-v_y|$. Assume:
--
--   1. every loss $(x,y)\mapsto\Psi_y(h(x))$ is measurable with values in $[0,B_\Psi]$, $B_\Psi>0$;
--   2. the suprema over $H_{S_p,\Lambda}$ of the empirical deviation, the ghost-sample difference and the Rademacher sums of the losses are measurable in the samples.
--
--   Then for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{S_p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_i\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{2\sqrt\pi\,\Lambda}{n}\Big[\sum_{i=1}^n\|x_i\|_2^2\Big]^{1/2}\kappa_p\,\big(L_1\sqrt c+L_2\big),
--   $$
--   where $\kappa_p=1$ if $p\le2$ and $\kappa_p=\min\{c,d\}^{\frac12-\frac1p}$ if $p>2$.
--
--   For $p>2$ this is the second case of eq. (16) with a smaller constant. For $p\le2$ it is the bound obtained from the Frobenius ball; it can be compared with the first case of (16), which for $q=2$ reads $\frac{2^{5/4}\pi\Lambda}{n\sqrt e}(2L_1\sqrt c+L_2)[\sum_i\|x_i\|_2^2]^{1/2}$.
--
--   **Formalization Note** The Schatten norm is written through the eigenvalues of $W^{\mathsf H}W$, and $\mathbb R^d$ is `EuclideanSpace ℝ (Fin d)`. The measurability hypotheses are inherited from the platform theorem `gaussian_complexity_data_dependent_bound_measurable` (Theorem 2).
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.3, Corollary 4, eq. (16), p. 11 (case p > 2, with improved constant; Frobenius-ball variant for p <= 2); proof of Corollary 4 in Section 6.1, pp. 27-28; Theorem 2 / eq. (37), p. 25

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Matrix
theorem schatten_norm_mcsvm_gaussian_data_dependent_bound_measurable {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let mat : (Fin c → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin c) ℝ := fun w r j => w j r
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), sch (mat w) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    (∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (L1 * Real.sqrt c + L2)}).toReal := by sorry

end FoundationsML.MultiClass
