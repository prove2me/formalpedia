-- Prove2me | Theorems.hex_01.hex_9a.Thm_FoundationsML_MultiClass_binary_vote_margin_bound_finite_eq8
-- name    : FoundationsML.MultiClass.binary_vote_margin_bound_finite_eq8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:10:52.411309+00:00
-- url     : https://prove2.me/theorems/019a1549-6208-5f4a-b5a8-bc1e4db166b0
-- title:
--   Margin bound for voting over a finite base class, Eq. (8) (Schapire et al., Theorem 1)
-- statement:
--   This is the margin bound for voting classifiers over a finite base class, in the explicit form of Eq. (8) in the proof of Theorem 1 of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, Section 2.1, p. 8).
--
--   **Setting.**
--
--   1. $\mathcal D$ is a distribution on $X\times\{-1,+1\}$.
--   2. $\mathcal H=\{h_j:j\in J\}$ is a finite nonempty family of measurable base classifiers $h_j:X\to\{-1,+1\}$.
--   3. $f=\sum_j a_jh_j$ is a weighted average: $a_j\ge0$ and $\sum_ja_j=1$.
--   4. $S=((x_1,y_1),\dots,(x_m,y_m))$ is an i.i.d. sample from $\mathcal D$, with $m\ge1$, and $\delta>0$.
--
--   **Statement.** There is a measurable event of probability at least $1-\delta$ over $S\sim\mathcal D^m$ on which, for every weighted average $f$, every $\theta>0$ and every integer $N\ge1$,
--   $$
--   \Pr_{\mathcal D}\big[yf(x)\le0\big]\le\Pr_S\big[yf(x)\le\theta\big]+2e^{-N\theta^2/8}+\sqrt{\frac1{2m}\ln\frac{N(N+1)^2|\mathcal H|^N}{\delta}} .
--   $$
--   Here $\Pr_S$ is the fraction of sample points satisfying the event.
--
--   Theorem 1 follows by choosing $N=\lceil(4/\theta^2)\ln(m/\ln|\mathcal H|)\rceil$. The bound does not depend on the number of base classifiers combined in $f$. It shows that a large empirical margin distribution implies small generalization error.
--
--   **Formalization Note.** Labels are Boolean, with $\mathrm{true}$ read as $+1$ and $\mathrm{false}$ as $-1$. The base class is indexed by a finite type $J$, so $|\mathcal H|$ is $|J|$.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 2.1, Theorem 1 and its proof, Eq. (8), p. 8

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset in
theorem binary_vote_margin_bound_finite_eq8 {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hh : ∀ j x, h j x = 1 ∨ h j x = -1) (hmeas : ∀ j, Measurable (h j))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × Bool), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ → ∀ N : ℕ, 0 < N →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          2 * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log (N * (N + 1) ^ 2 * Fintype.card J ^ N / δ) / (2 * m)) := by sorry

end FoundationsML.MultiClass
