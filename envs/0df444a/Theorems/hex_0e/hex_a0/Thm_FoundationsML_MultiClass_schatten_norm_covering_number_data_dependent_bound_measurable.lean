-- Prove2me | Theorems.hex_0e.hex_a0.Thm_FoundationsML_MultiClass_schatten_norm_covering_number_data_dependent_bound_measurable
-- name    : FoundationsML.MultiClass.schatten_norm_covering_number_data_dependent_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:17:56.703777+00:00
-- url     : https://prove2.me/theorems/0ea0e88a-4427-5feb-a63b-fe5adb646656
-- title:
--   Corollary 10: $A_{S_p}\le\frac{27L\Lambda\max_i\|x_i\|_2}{\sqrt n}\kappa_p(1+\log_2^{3/2}(\sqrt2n^{3/2}c))$, $\kappa_p=1$ or $\min\{c,d\}^{1/2-1/p}$ (given Thm 23 covering bound)
-- statement:
--   This is Corollary 10 of Lei, Dogan, Zhou and Kloft: the covering-number-based generalization bound for Schatten-$p$ norm regularized multi-class predictors with losses that are Lipschitz with respect to the $\ell_\infty$-norm. It is stated under explicit measurability hypotheses, with the covering-number estimate of Theorem 23 as a hypothesis.
--
--   Let $n,c,d\ge1$, $p\ge1$, $\Lambda>0$, and let $D$ be a probability measure on $\mathbb R^d\times\{1,\dots,c\}$; let $S=((x_1,y_1),\dots,(x_n,y_n))\sim D^n$. Predictors are matrices $W=(w_1,\dots,w_c)\in\mathbb R^{d\times c}$ acting by $h_W(x)=(\langle w_j,x\rangle)_{j=1}^c$. The hypothesis space is
--   $$
--   H_{S_p,\Lambda}=\{h_W:\ \|W\|_{S_p}\le\Lambda\},\qquad \|W\|_{S_p}=\Big(\sum_k\lambda_k(W^\top W)^{p/2}\Big)^{1/p}.
--   $$
--   Let $\Psi_y:\mathbb R^c\to\mathbb R$ be $L$-Lipschitz with respect to $\|\cdot\|_\infty$, $L>0$, with losses in $[0,B_\Psi]$, $B_\Psi>0$. Write $B(S)=\max_i\|x_i\|_2$, and let $R(S)=\mathfrak R_{nc}(\tilde H_{S_p})$ be the worst-case Rademacher complexity of the linear class $V\mapsto\langle W,V\rangle$, $\|W\|_{S_p}\le\Lambda$, on the enlarged set $\tilde S$ of eq. (9), as in Proposition 8. Assume:
--
--   1. the losses are measurable, and the suprema over $H_{S_p,\Lambda}$ of the empirical deviation, the ghost-sample difference and the Rademacher sums are measurable in the samples;
--   2. $\hat B_\Psi\le2e\hat BncL$ with $\hat B=\Lambda B(S)$ (by eq. (61), $\Lambda B(S)$ bounds the paper's $\hat B$);
--   3. (Theorem 23) for every $\epsilon>4LR(S)$ the projected loss class has a finite $(\epsilon,\ell_\infty)$-cover, and
--   $$
--   \log\mathcal N_\infty(\epsilon)\le\frac{16ncL^2R(S)^2}{\epsilon^2}\log\frac{2e\Lambda B(S)ncL}{\epsilon}.
--   $$
--
--   Then for $0<\delta<1$, with probability at least $1-\delta$, every $h\in H_{S_p,\Lambda}$ satisfies
--   $$
--   \mathbb E\Psi_y(h(x))-\frac1n\sum_i\Psi_{y_i}(h(x_i))-3B_\Psi\sqrt{\frac{\log(2/\delta)}{2n}}\le\frac{27L\Lambda B(S)}{\sqrt n}\,\kappa_p\,\Big(1+\log_2^{3/2}\big(\sqrt2\,n^{3/2}c\big)\Big),
--   $$
--   where $\kappa_p=1$ if $p\le2$ and $\kappa_p=\min\{c,d\}^{\frac12-\frac1p}$ if $p>2$. The left-hand side, maximized over $h$, is $A_{S_p}$ of eq. (5).
--
--   For $p\le2$ the bound does not depend on the number of classes except through logarithmic factors.
--
--   **Formalization Note** Feature vectors are elements of `Fin d → ℝ`, and the Schatten norm is written through the eigenvalues of $W^{\mathsf H}W$, as in the platform theorem `schatten_norm_worst_case_rademacher_complexity_bounds` (Proposition 8). $R(S)$ is that theorem's expression maximized over the choices $V$ of points from $\tilde S$. The inequality $\hat B\le\Lambda\max_i\|x_i\|_2$ (eq. (61)) is the platform theorem `schatten_norm_ge_max_column_norm`. The hypotheses are stated with this upper bound, which makes them weaker than with the actual $\hat B$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 3.4, Corollary 10, p. 13; proof in Section 6.2 (Proof of Corollary 10, eq. (61)), pp. 31-32, from Theorem 6, Proposition 8 (eq. (21)), eq. (36) and Theorem 23 (p. 29)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset Matrix
theorem schatten_norm_covering_number_data_dependent_bound_measurable {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure ((Fin d → ℝ) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ y u v, |Ψ y u - Ψ y v| ≤ L * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |u j - v j|))
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set ((Fin d → ℝ) → Fin c → ℝ) :=
      {h | ∃ W : Matrix (Fin d) (Fin c) ℝ, sch W ≤ Λ ∧ h = fun x j => ∑ r, W r j * x r}
    let B : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => Real.sqrt (∑ r, (S i).1 r ^ 2))
    let R : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * (S (V a).1).1 r) /
          2 ^ (n * c) / (n * c)
    (∀ h ∈ H, ∀ z : (Fin d → ℝ) × Fin c, Ψ z.2 (h z.1) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : (Fin d → ℝ) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → (Fin d → ℝ) × Fin c) × (Fin n → (Fin d → ℝ) × Fin c) =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ h ∈ H,
      Real.sqrt ((1 / n) * ∑ i, Ψ (S i).2 (h (S i).1) ^ 2) ≤
        2 * Real.exp 1 * (Λ * B S) * n * c * L) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * L * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * L * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * L ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * L / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → (Fin d → ℝ) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * L * Λ * B S / Real.sqrt n * (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by sorry

end FoundationsML.MultiClass
