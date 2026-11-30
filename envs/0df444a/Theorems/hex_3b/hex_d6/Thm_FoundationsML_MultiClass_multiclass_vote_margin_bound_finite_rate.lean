-- Prove2me | Theorems.hex_3b.hex_d6.Thm_FoundationsML_MultiClass_multiclass_vote_margin_bound_finite_rate
-- name    : FoundationsML.MultiClass.multiclass_vote_margin_bound_finite_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:38.927193+00:00
-- url     : https://prove2.me/theorems/3bd641cf-33de-4870-b925-b9f311addcc7
-- title:
--   Multiclass margin bound, finite base class, explicit rate with $N_\theta=\lceil\frac4{\theta^2}\ln\frac{mk^2}{\ln|\mathcal H|}\rceil$ (BTM Theorem 6)
-- statement:
--   This is the explicit-rate form of the finite-base-class multiclass margin bound, Theorem 6 of Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5):1651–1686, 1998, Appendix A. It is obtained from the bound uniform in $N$ with the choice of $N$ made at the end of the proof.
--
--   **Setting.** As in `multiclass_vote_margin_bound_finite_uniform_N`:
--
--   - $\mathcal D$ is a distribution on $X\times Y$ with $|Y|=k\ge2$.
--   - $\mathcal H$ is a finite set of measurable base classifiers $h:X\times Y\to\{0,1\}$ with $|\mathcal H|\ge2$.
--   - $f=\sum_ha_hh$ ranges over convex combinations, with multiclass margin $\operatorname{margin}(f,x,y)=f(x,y)-\max_{\ell\ne y}f(x,\ell)$.
--   - $S\sim\mathcal D^m$ with $m\ge1$.
--
--   **Statement.** For $\theta>0$, let
--   $$N_\theta=\max\Big(1,\Big\lceil\frac4{\theta^2}\ln\frac{mk^2}{\ln|\mathcal H|}\Big\rceil\Big).$$
--   For every $\delta>0$ there is a measurable event $E$ with $\mathcal D^m(E)\ge1-\delta$ such that for every $S\in E$, every $f$, and every $\theta>0$,
--   $$\mathbf P_{\mathcal D}[\operatorname{margin}(f,x,y)\le0]\le\mathbf P_S[\operatorname{margin}(f,x,y)\le\theta]+\sqrt{\frac{\ln|\mathcal H|}{m}}+\sqrt{\frac1{2m}\ln\Big(\frac{N_\theta(N_\theta+1)^2|\mathcal H|^{N_\theta}}{\delta}\Big)}.$$
--
--   The choice of $N_\theta$ makes the approximation error $k\,e^{-N\theta^2/8}$ at most $\sqrt{\ln|\mathcal H|/m}$. Since $N_\theta=O(\theta^{-2}\log(mk))$, the last term is
--   $$O\Big(\frac1{\sqrt m}\Big(\frac{\log(mk)\log|\mathcal H|}{\theta^2}+\log\frac1\delta\Big)^{1/2}\Big),$$
--   which is the rate stated in Theorem 6.
--
--   **Formalization Note.** $N_\theta$ is written with `Nat.ceil` and `max 1`, with $k$ = `Fintype.card L` and $|\mathcal H|$ = `Fintype.card J`.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://doi.org/10.1214/aos/1024691352), Appendix A, Theorem 6 (finite H): final step 'Setting N = ceil((4/theta^2) ln(mk^2/ln|H|)) gives the result' (preprint p. 27)

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory Finset in
theorem multiclass_vote_margin_bound_finite_rate {X L J : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype J] [Nonempty J]
    (hJ : 2 ≤ Fintype.card J)
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : J → X → L → ℝ) (hh : ∀ j x l, h j x l = 0 ∨ h j x l = 1)
    (hmeas : ∀ j l, Measurable fun x => h j x l)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ →
        D.real {z | ∑ j, a j * h j z.1 z.2 - (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
            (fun l => ∑ j, a j * h j z.1 l) ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i => ∑ j, a j * h j (S i).1 (S i).2 -
            (univ.erase (S i).2).sup' univ_nontrivial.erase_nonempty
              (fun l => ∑ j, a j * h j (S i).1 l) ≤ θ).card : ℝ) +
          Real.sqrt (Real.log (Fintype.card J) / m) +
          Real.sqrt (Real.log (
            (max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
              Real.log (Fintype.card J))⌉₊ : ℕ) *
            ((max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
              Real.log (Fintype.card J))⌉₊ : ℕ) + 1) ^ 2 * Fintype.card J ^
            (max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
              Real.log (Fintype.card J))⌉₊) / δ) / (2 * m)) := by sorry

end FoundationsML.MultiClass
