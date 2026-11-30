-- Prove2me | Theorems.hex_19.hex_6c.Thm_LefebvreVariations_bvh_edge_universality_norm_tail
-- name    : LefebvreVariations.bvh_edge_universality_norm_tail
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:56:58.532411+00:00
-- url     : https://prove2.me/theorems/196c2a49-a396-44d2-ba1d-98f69e93c4a0
-- title:
--   Lefebvre's variations, No. 354 — on a theme by Brailovskaya and van Handel: the spectral norm of a bounded random matrix sum concentrates around the expected norm of its Gaussian model
-- statement:
--   There is a universal constant $C>0$ such that, for all data as below and every $t\ge0$,
--   $$\mathbf P\Big[\,\big|\|X\|-\mathbf E\|G\|\big|>C\varepsilon(t)\Big]\ \le\ D\,e^{-t},\qquad \varepsilon(t)=\sigma_*t^{1/2}+R^{1/3}\sigma^{2/3}t^{2/3}+Rt .$$
--
--   Let $D\ge 2$ and $n\ge 0$, let $\Omega$ be a finite nonempty set, let $Z_0\in M_D(\mathbb C)$ be Hermitian, and let $Z_1,\dots,Z_n:\Omega\to M_D(\mathbb C)$ take Hermitian values with $\sum_{\omega\in\Omega}Z_i(\omega)=0$ for each $i$. Draw $\omega=(\omega_1,\dots,\omega_n)$ uniformly from $\Omega^n$ and put $X=Z_0+\sum_i Z_i(\omega_i)$. Let $G=Z_0+\sum_{i\le n,\ \omega\in\Omega}g_{i\omega}\,|\Omega|^{-1/2}Z_i(\omega)$ with $g_{i\omega}$ i.i.d. real standard Gaussians (the Gaussian model with the same mean and covariance as $X$). Write
--   $$\sigma=\big\|\mathbf E[(X-\mathbf EX)^2]\big\|^{1/2},\quad \sigma_*=\sup_{\|v\|=\|w\|=1}\mathbf E\big[|\langle v,(X-\mathbf EX)w\rangle|^2\big]^{1/2},\quad R=\max_{i,\omega}\|Z_i(\omega)\|.$$
--
--   This is the concentration form of the edge universality principle of Brailovskaya and van Handel: the spectral norm of a sum of independent bounded centred self-adjoint matrices is within $C\varepsilon(t)$ of the expected norm of the Gaussian model, except with probability $De^{-t}$. The bound on the difference of expectations in the same corollary is not part of this statement.
--
--   **Formalization Note** Matrices are `Matrix (Fin D) (Fin D) ℂ`; `Ω` is a `Fintype` with `Nonempty`; the uniform average over `Ω^n` is the sum over `Fin n → Ω` divided by its cardinality; `σStar` is a supremum over unit vectors of `EuclideanSpace ℂ (Fin D)`; `R` is a supremum over `Fin n` and `Ω` (it is `0` when `n = 0`); `E‖G‖` is the Bochner integral against `Measure.pi fun _ => gaussianReal 0 1` on `Fin n × Ω → ℝ`. The constant `C` is existential, positive and independent of all data. The probability is the proportion of `ω : Fin n → Ω` for which `C ε(t) < |‖X ω‖ - E‖G‖|`.
--
--   **Why this is a variation.** This varies Brailovskaya-van Handel (GAFA 2024) Corollary 2.7, the open platform theorem BrailovskayaVanHandel.prob_abs_norm_sub_gaussian_gt_le_and_abs_expect_norm_sub_le, whose conclusion is a conjunction of a tail bound and a bound on |E||X|| - E||G|||. It keeps only the tail bound P[| ||X|| - E||G|| | > C eps(t)] <= D e^-t (first conjunct, with its own existential constant), so it is strictly weaker than the parent, which also asserts the bound on the difference of expectations; it is not formally linked to it. Truth rests on Corollary 2.7 (second displayed bound, norm version) and Theorem 2.6, which I read in the arXiv version, and on the parent's model matching Section 2.1 of the paper.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Brailovskaya, T. and van Handel, R., Universality and sharp matrix concentration inequalities, Geom. Funct. Anal. 34 (2024) 1734-1838, doi:10.1007/s00039-024-00692-9 (arXiv:2201.05142, page numbers of the arXiv version), Corollary 2.7 (Edge universality, p. 12) with Theorem 2.6 (p. 11), the model (2.1), the Gaussian model of Section 2.1.2 (pp. 8-9) and the parameters of Section 2.1.4 (p. 10). Read in the arXiv PDF: Corollary 2.7 states P[|lambda_max(X) - E lambda_max(G)| > C eps(t)] <= d e^(-t) and |E lambda_max(X) - E lambda_max(G)| <~ sigma_*(X)(log d)^(1/2) + R(X)^(1/3) sigma(X)^(2/3)(log d)^(2/3) + R(X) log d, and that the same bounds hold with ||X||, ||G|| in place of lambda_max.

import Mathlib

set_option autoImplicit false

open Matrix ComplexConjugate MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace LefebvreVariations

theorem bvh_edge_universality_norm_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (D n : ℕ) (Ω : Type) [Fintype Ω] [Nonempty Ω]
      (Z₀ : Matrix (Fin D) (Fin D) ℂ) (Z : Fin n → Ω → Matrix (Fin D) (Fin D) ℂ), 2 ≤ D →
      Z₀.IsHermitian → (∀ i ω, (Z i ω).IsHermitian) → (∀ i, ∑ ω, Z i ω = 0) →
      let card : ℝ := Fintype.card (Fin n → Ω)
      let X : (Fin n → Ω) → Matrix (Fin D) (Fin D) ℂ := fun ω => Z₀ + ∑ i, Z i (ω i)
      let EX : Matrix (Fin D) (Fin D) ℂ := (card : ℂ)⁻¹ • ∑ ω, X ω
      let σ : ℝ := Real.sqrt
        ‖toEuclideanCLM (𝕜 := ℂ) ((card : ℂ)⁻¹ • ∑ ω, (X ω - EX) * (X ω - EX))‖
      let σStar : ℝ := ⨆ (v : EuclideanSpace ℂ (Fin D)) (w : EuclideanSpace ℂ (Fin D))
        (_ : ‖v‖ = 1 ∧ ‖w‖ = 1),
        Real.sqrt ((∑ ω, ‖⟪v, toEuclideanCLM (𝕜 := ℂ) (X ω - EX) w⟫_ℂ‖ ^ 2) / card)
      let R : ℝ := ⨆ (i : Fin n) (ω : Ω), ‖toEuclideanCLM (𝕜 := ℂ) (Z i ω)‖
      let A : Fin n × Ω → Matrix (Fin D) (Fin D) ℂ :=
        fun k => (((Real.sqrt (Fintype.card Ω))⁻¹ : ℝ) : ℂ) • Z k.1 k.2
      let G : (Fin n × Ω → ℝ) → Matrix (Fin D) (Fin D) ℂ := fun g => Z₀ + ∑ k, (g k : ℂ) • A k
      let γ : Measure (Fin n × Ω → ℝ) := Measure.pi fun _ => gaussianReal 0 1
      let EnormG : ℝ := ∫ g, ‖toEuclideanCLM (𝕜 := ℂ) (G g)‖ ∂γ

      ∀ t : ℝ, 0 ≤ t →
        ((Finset.univ.filter fun ω : Fin n → Ω =>
            C * (σStar * Real.sqrt t + R ^ ((1 : ℝ) / 3) * σ ^ ((2 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) +
              R * t) < |‖toEuclideanCLM (𝕜 := ℂ) (X ω)‖ - EnormG|).card : ℝ) / card ≤
          D * Real.exp (-t) := by
  sorry

end LefebvreVariations
