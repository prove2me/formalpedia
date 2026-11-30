-- Prove2me | Theorems.hex_3a.hex_ce.Thm_FoundationsML_MultiClass_multiclass_vote_margin_bound_finite_uniform_N
-- name    : FoundationsML.MultiClass.multiclass_vote_margin_bound_finite_uniform_N
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:18.491201+00:00
-- url     : https://prove2.me/theorems/3aced4e7-dd10-46c9-82b4-a1b5c1422381
-- title:
--   Multiclass margin bound, finite base class, uniform in $N$: $\ldots+ke^{-N\theta^2/8}+\sqrt{\frac1{2m}\ln\frac{N(N+1)^2|\mathcal H|^N}{\delta}}$
-- statement:
--   This is the finite-base-class multiclass margin bound of Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5):1651–1686, 1998, Appendix A, Theorem 6, in exactly the form displayed in its proof (preprint p. 27). Unlike `multiclass_vote_margin_bound_finite`, the bound holds simultaneously for **all** approximation sizes $N\ge1$, so $N$ may be chosen after seeing the sample and the margin $\theta$.
--
--   **Setting.** As in `multiclass_vote_margin_bound_finite`:
--
--   - $\mathcal D$ is a distribution on $X\times Y$ with $|Y|=k\ge2$ labels.
--   - $\mathcal H$ is a finite set of measurable base classifiers $h:X\times Y\to\{0,1\}$.
--   - $f=\sum_ha_hh$ ranges over convex combinations, with margin
--   $$\operatorname{margin}(f,x,y)=f(x,y)-\max_{\ell\ne y}f(x,\ell).$$
--   - $S\sim\mathcal D^m$ with $m\ge1$, and $\mathbf P_S$ is the empirical frequency.
--
--   **Statement.** For every $\delta>0$ there is a measurable event $E$ with $\mathcal D^m(E)\ge1-\delta$ such that for every $S\in E$, every $f$, every $\theta>0$, and every $N\ge1$,
--   $$\mathbf P_{\mathcal D}[\operatorname{margin}(f,x,y)\le0]\le\mathbf P_S[\operatorname{margin}(f,x,y)\le\theta]+k\,e^{-N\theta^2/8}+\sqrt{\frac1{2m}\ln\Big(\frac{N(N+1)^2|\mathcal H|^N}{\delta}\Big)}.$$
--
--   The paper then sets $N=\lceil(4/\theta^2)\ln(mk^2/\ln|\mathcal H|)\rceil$, which gives the rate
--   $$O\Big(\frac1{\sqrt m}\Big(\frac{\log(mk)\log|\mathcal H|}{\theta^2}+\log\frac1\delta\Big)^{1/2}\Big)$$
--   of Theorem 6. Uniformity in $N$ is what makes this choice legitimate: $N$ depends on $\theta$, and $\theta$ is arbitrary.
--
--   **Formalization Note.** Conventions are the same as in `multiclass_vote_margin_bound_finite`. $N$ is a natural number with $N\ge1$, and $|\mathcal H|$ is `Fintype.card J`.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://doi.org/10.1214/aos/1024691352), Appendix A, Theorem 6 (finite H), displayed bound in the proof valid for all theta>0 and N>=1 with probability 1-delta (preprint p. 27; delta_N = delta/(N(N+1)) as in the proof of Theorem 1)

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory Finset in
theorem multiclass_vote_margin_bound_finite_uniform_N {X L J : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype J] [Nonempty J]
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : J → X → L → ℝ) (hh : ∀ j x l, h j x l = 0 ∨ h j x l = 1)
    (hmeas : ∀ j l, Measurable fun x => h j x l)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ → ∀ N : ℕ, 0 < N →
        D.real {z | ∑ j, a j * h j z.1 z.2 - (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
            (fun l => ∑ j, a j * h j z.1 l) ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i => ∑ j, a j * h j (S i).1 (S i).2 -
            (univ.erase (S i).2).sup' univ_nontrivial.erase_nonempty
              (fun l => ∑ j, a j * h j (S i).1 l) ≤ θ).card : ℝ) +
          Fintype.card L * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log (N * (N + 1) ^ 2 * Fintype.card J ^ N / δ) / (2 * m)) := by sorry

end FoundationsML.MultiClass
