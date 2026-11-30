-- Prove2me | Theorems.hex_1b.hex_97.Thm_FoundationsML_MultiClass_ecoc_hamming_margin_bound_rate
-- name    : FoundationsML.MultiClass.ecoc_hamming_margin_bound_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:56.82818+00:00
-- url     : https://prove2.me/theorems/1b9771ac-a93b-5e93-8b90-fd415d70c13c
-- title:
--   Explicit-rate margin bound for Hamming-decoded ECOC (Boosting the margin, Sec. 4 + App. A, Thm 6)
-- statement:
--   This is the explicit-rate margin bound for error-correcting output codes (ECOC) with Hamming decoding. It is obtained by viewing ECOC as a voting method, as in Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5), 1998, Section 4 (p. 16), and applying their Appendix A, Theorem 6 (finite case) with the approximation size $N=\lceil(4/\theta^2)\ln(mk^2/\ln|\mathcal H|)\rceil$.
--
--   **Setting.**
--
--   1. $\mathcal D$ is a probability distribution on $X\times Y$, where $Y$ is a finite label set with $k\ge2$ labels.
--   2. $\{c_\kappa:\kappa\in K\}$ is a finite nonempty family of measurable binary classifiers $c_\kappa:X\to\mathbb Z$.
--   3. $M:Y\times\{1,\dots,T\}\to\mathbb Z$ is a code matrix with $T\ge1$ columns, and $T|K|\ge2$.
--
--   A choice $\kappa\in K^T$ assigns a classifier to each column. On an instance $x$, the Hamming distance of the codeword of label $\ell$ is
--   $$
--   d_\kappa(x,\ell)=\#\{t:\ M(\ell,t)\ne c_{\kappa_t}(x)\}.
--   $$
--   For $\theta>0$ let
--   $$
--   N_\theta=\max\Big(1,\Big\lceil\frac4{\theta^2}\ln\frac{mk^2}{\ln(T|K|)}\Big\rceil\Big).
--   $$
--
--   **Statement.** Let $S\sim\mathcal D^m$ with $m\ge1$, and let $\delta>0$. There is a measurable event $E$ with $\mathcal D^m(E)\ge1-\delta$ such that, for every $S\in E$, every $\kappa\in K^T$, and every $\theta>0$,
--   $$
--   \Pr_{\mathcal D}\big[\exists\ell\ne y:\ d_\kappa(x,\ell)\le d_\kappa(x,y)\big]\le\frac1m\#\Big\{i:\ \min_{\ell\ne y_i}d_\kappa(x_i,\ell)-d_\kappa(x_i,y_i)\le\theta T\Big\}+\sqrt{\frac{\ln(T|K|)}{m}}+\sqrt{\frac{\ln\big(N_\theta(N_\theta+1)^2(T|K|)^{N_\theta}/\delta\big)}{2m}}.
--   $$
--
--   The left side bounds the probability that Hamming decoding fails to identify the correct label uniquely. The first term on the right is the empirical distribution of the Hamming-distance gap, the ECOC analogue of the margin distribution. With this choice of $N_\theta$, the right side is
--   $$
--   \frac1m\#\{\dots\}+O\Big(\frac1{\sqrt m}\Big(\frac{\log(mk)\log(T|K|)}{\theta^2}+\log\frac1\delta\Big)^{1/2}\Big),
--   $$
--   uniformly over all column assignments and margins.
--
--   **Formalization Note.** The voting representation uses the $T|K|$ base classifiers $(x,\ell)\mapsto\mathbf 1[M(\ell,t)=c_\kappa(x)]$.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://projecteuclid.org/euclid.aos/1024691352), Section 4, p. 16 (ECOC viewed as a voting method) combined with Appendix A, Theorem 6 (finite base class, N = ceil((4/theta^2) ln(m k^2 / ln|H|)))

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory Finset in
theorem ecoc_hamming_margin_bound_rate {X L K : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K] [Nonempty K]
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (c : K → X → ℤ) (hc : ∀ k, Measurable (c k)) (T : ℕ) (hT : 0 < T) (M : L → Fin T → ℤ)
    (hJ : 2 ≤ T * Fintype.card K) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    let hd : (Fin T → K) → X → L → ℝ :=
      fun κ x l => ((univ.filter fun t => M l t ≠ c (κ t) x).card : ℝ)
    let Nθ : ℝ → ℕ := fun θ => max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
      Real.log (T * Fintype.card K : ℕ))⌉₊
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ κ : Fin T → K, ∀ θ : ℝ, 0 < θ →
        D.real {z | ¬ ∀ l, l ≠ z.2 → hd κ z.1 z.2 < hd κ z.1 l} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (univ.erase (S i).2).inf' univ_nontrivial.erase_nonempty (hd κ (S i).1) -
              hd κ (S i).1 (S i).2 ≤ θ * T).card : ℝ) +
          Real.sqrt (Real.log (T * Fintype.card K : ℕ) / m) +
          Real.sqrt (Real.log ((Nθ θ : ℝ) * ((Nθ θ : ℝ) + 1) ^ 2 *
            ((T * Fintype.card K : ℕ) : ℝ) ^ Nθ θ / δ) / (2 * m)) := by sorry

end FoundationsML.MultiClass
