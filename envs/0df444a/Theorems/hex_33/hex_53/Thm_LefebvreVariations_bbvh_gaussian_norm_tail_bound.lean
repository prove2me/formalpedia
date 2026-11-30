-- Prove2me | Theorems.hex_33.hex_53.Thm_LefebvreVariations_bbvh_gaussian_norm_tail_bound
-- name    : LefebvreVariations.bbvh_gaussian_norm_tail_bound
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:55:05.580406+00:00
-- url     : https://prove2.me/theorems/335376bd-7986-568d-b898-39bf5cb21319
-- title:
--   Lefebvre's variations, No. 352 — on a theme by Bandeira, Boedihardjo and van Handel: the spectral norm of a Gaussian random matrix has a Gaussian upper tail around the free-probability bound
-- statement:
--   There is a universal constant $C>0$ such that, for all data as below and every $t\ge 0$,
--   $$\mathbf P\big[\ \|X\| > b + C\,\sigma_*\,t\ \big]\ \le\ e^{-t^2}.$$
--
--   Let $D\ge 2$, let $\iota$ be a finite index set, let $A_0$ and $A_i$ ($i\in\iota$) be arbitrary complex $D\times D$ matrices, and let $X=A_0+\sum_i g_iA_i$ with $g_i$ i.i.d. real standard Gaussians. Put
--   $$s_1=\Big\|\sum_i A_i^*A_i\Big\|^{1/2},\quad s_2=\Big\|\sum_i A_iA_i^*\Big\|^{1/2},\quad \sigma=\max(s_1,s_2),\quad \sigma_*=\sup_{\|v\|=\|w\|=1}\Big(\sum_i|\langle v,A_iw\rangle|^2\Big)^{1/2},$$
--   $v=\|\mathrm{Cov}\|^{1/2}$ where $\mathrm{Cov}_{(j,k),(l,m)}=\sum_i (A_i)_{jk}\overline{(A_i)_{lm}}$, and
--   $$b=\|A_0\|+s_1+s_2+C\,v^{1/2}\sigma^{1/2}(\log D)^{3/4}.$$
--
--   This is the concentration half of the sharp norm bound for Gaussian random matrices of Bandeira, Boedihardjo and van Handel (intrinsic freeness): the norm of $X$ exceeds the free-model bound $b$ by $C\sigma_* t$ only with probability $e^{-t^2}$, where $\sigma_*$ is the weak variance. The bound on the expectation in the same corollary is not part of this statement.
--
--   **Formalization Note** Matrices are `Matrix (Fin D) (Fin D) ℂ` with `2 ≤ D`; `ι` is a `Fintype`; norms are operator norms via `toEuclideanCLM`; `σStar` is a supremum over unit vectors of `EuclideanSpace ℂ (Fin D)`; the measure is `Measure.pi fun _ => gaussianReal 0 1`. The constant `C` is existentially quantified, positive and independent of `D`, `ι`, `A_0`, `A_i`. The empty index set is allowed (then `X=A_0` and `b=‖A_0‖`). The probability is the Gaussian product measure of the set of `g` with `b + C σ_* t < ‖X g‖`, compared as an extended nonnegative real with `ENNReal.ofReal (Real.exp (-t^2))`.
--
--   **Why this is a variation.** This varies Corollary 2.2 with Lemma 2.5 of Bandeira, Boedihardjo and van Handel (Invent. Math. 2023), the open platform theorem BandeiraBoedihardjoVanHandel.prob_norm_gaussian_gt_le_and_integral_norm_le, whose conclusion is a conjunction of a tail bound and an expectation bound sharing one constant C. This statement keeps only the tail bound P[||X|| > b + C sigma_* t] <= exp(-t^2) (first conjunct, with its own existential constant), so it is strictly weaker than the parent, which also asserts E||X|| <= b; it is not formally linked to it. Truth rests on the paper's Corollary 2.2 and Lemma 2.5, which I read, and on the parent being a faithful transcription of them.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Bandeira, A. S., Boedihardjo, M. T. and van Handel, R., Matrix concentration inequalities and free probability, Invent. Math. 234 (2023) 419-487, doi:10.1007/s00222-023-01204-6 (arXiv:2108.06312v2, page numbers of the arXiv version), Corollary 2.2 (p. 10) combined with Lemma 2.5 (Pisier, p. 11), model (2.1) on p. 9. Read in the arXiv PDF: Corollary 2.2 states P[||X|| > ||X_free|| + C v~(X)(log d)^(3/4) + C sigma_*(X) t] <= exp(-t^2) for all t >= 0, and moreover E||X|| <= ||X_free|| + C v~(X)(log d)^(3/4); Lemma 2.5 gives ||X_free|| <= ||A_0|| + ||sum A_i^* A_i||^(1/2) + ||sum A_i A_i^*||^(1/2).

import Mathlib

set_option autoImplicit false

open Matrix ComplexConjugate MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace LefebvreVariations

theorem bbvh_gaussian_norm_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (ι : Type) [Fintype ι]
      (A₀ : Matrix (Fin D) (Fin D) ℂ) (A : ι → Matrix (Fin D) (Fin D) ℂ), 2 ≤ D →
      let X : (ι → ℝ) → Matrix (Fin D) (Fin D) ℂ := fun g => A₀ + ∑ i, (g i : ℂ) • A i
      let γ : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1
      let s₁ : ℝ := Real.sqrt ‖toEuclideanCLM (𝕜 := ℂ) (∑ i, (A i)ᴴ * A i)‖
      let s₂ : ℝ := Real.sqrt ‖toEuclideanCLM (𝕜 := ℂ) (∑ i, A i * (A i)ᴴ)‖
      let σ : ℝ := max s₁ s₂
      let σStar : ℝ := ⨆ (v : EuclideanSpace ℂ (Fin D)) (w : EuclideanSpace ℂ (Fin D))
        (_ : ‖v‖ = 1 ∧ ‖w‖ = 1),
        Real.sqrt (∑ i, ‖⟪v, toEuclideanCLM (𝕜 := ℂ) (A i) w⟫_ℂ‖ ^ 2)
      let Cov : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
        fun p q => ∑ i, A i p.1 p.2 * conj (A i q.1 q.2)
      let v : ℝ := Real.sqrt ‖toEuclideanCLM (𝕜 := ℂ) Cov‖
      let bound : ℝ := ‖toEuclideanCLM (𝕜 := ℂ) A₀‖ + s₁ + s₂ +
        C * Real.sqrt v * Real.sqrt σ * Real.log D ^ ((3 : ℝ) / 4)
      ∀ t : ℝ, 0 ≤ t →
        γ {g | bound + C * σStar * t < ‖toEuclideanCLM (𝕜 := ℂ) (X g)‖} ≤
          ENNReal.ofReal (Real.exp (-t ^ 2)) := by
  sorry

end LefebvreVariations
