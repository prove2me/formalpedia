-- Prove2me | Theorems.hex_45.hex_4c.Thm_FoundationsML_MultiClass_ecoc_hamming_margin_bound_finite
-- name    : FoundationsML.MultiClass.ecoc_hamming_margin_bound_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:49.081343+00:00
-- url     : https://prove2.me/theorems/454c97af-2081-446c-a526-c1fbe3ad5636
-- title:
--   Margin bound for Hamming-decoded ECOC via voting (Boosting the margin, Sec. 4 + App. A)
-- statement:
--   This is a margin-based generalization bound for error-correcting output codes (ECOC) with Hamming decoding. It is obtained, as suggested in Schapire, Freund, Bartlett and Lee, *Boosting the margin: a new explanation for the effectiveness of voting methods*, Annals of Statistics 26(5), 1998, Section 4 (p. 16), by viewing ECOC as a voting method and applying the multiclass margin bound of their Appendix A (Theorem 6, finite case).
--
--   **Setting.**
--
--   1. $\mathcal D$ is a probability distribution on $X\times Y$, where $Y$ is a finite label set with $k\ge2$ labels.
--   2. $\{c_\kappa:\kappa\in K\}$ is a finite nonempty family of measurable binary classifiers $c_\kappa:X\to\mathbb Z$ (for instance, with values in $\{-1,+1\}$).
--   3. $M:Y\times\{1,\dots,T\}\to\mathbb Z$ is a code matrix with $T\ge1$ columns.
--
--   An ECOC predictor is specified by the choice $\kappa=(\kappa_1,\dots,\kappa_T)\in K^T$ of the classifier trained for each column. On an instance $x$, the Hamming distance of the codeword of label $\ell$ is
--   $$
--   d_\kappa(x,\ell)=\#\{t:\ M(\ell,t)\ne c_{\kappa_t}(x)\}.
--   $$
--   Hamming decoding is correct on $(x,y)$ when $y$ is the unique closest codeword, that is, when $d_\kappa(x,y)<d_\kappa(x,\ell)$ for all $\ell\ne y$.
--
--   **Statement.** Let $S\sim\mathcal D^m$ with $m\ge1$, and let $N\ge1$ and $\delta>0$. There is a measurable event $E$ with $\mathcal D^m(E)\ge1-\delta$ such that, for every $S\in E$, every choice $\kappa\in K^T$, and every $\theta>0$,
--   $$
--   \Pr_{\mathcal D}\big[\text{Hamming decoding is not uniquely correct}\big]\le\frac1m\#\Big\{i:\ \min_{\ell\ne y_i}d_\kappa(x_i,\ell)-d_\kappa(x_i,y_i)\le\theta T\Big\}+k\,e^{-N\theta^2/8}+\sqrt{\frac{\ln\big((N+1)(T|K|)^N/\delta\big)}{2m}}.
--   $$
--
--   The empirical term is the fraction of training examples whose Hamming-distance gap is at most $\theta T$, which is the ECOC analogue of the margin distribution. The bound holds simultaneously for all column assignments $\kappa$ and all $\theta>0$.
--
--   **Formalization Note.** The base classifiers of the voting representation are $(x,\ell)\mapsto\mathbf 1[M(\ell,t)=c_\kappa(x)]$ for $(t,\kappa)\in\{1,\dots,T\}\times K$. $\mathcal D^m$ is `Measure.pi`, and probabilities are `Measure.real`.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Annals of Statistics 26(5):1651-1686, 1998 (https://projecteuclid.org/euclid.aos/1024691352), Section 4, p. 16 (ECOC viewed as a voting method, margins measured as for boosting) combined with Appendix A, Theorem 6 (finite base class, fixed N)

import Mathlib

namespace FoundationsML.MultiClass

open Classical MeasureTheory Finset in
theorem ecoc_hamming_margin_bound_finite {X L K : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K] [Nonempty K]
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (c : K → X → ℤ) (hc : ∀ k, Measurable (c k)) (T : ℕ) (hT : 0 < T) (M : L → Fin T → ℤ)
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    let hd : (Fin T → K) → X → L → ℝ :=
      fun κ x l => ((univ.filter fun t => M l t ≠ c (κ t) x).card : ℝ)
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ κ : Fin T → K, ∀ θ : ℝ, 0 < θ →
        D.real {z | ¬ ∀ l, l ≠ z.2 → hd κ z.1 z.2 < hd κ z.1 l} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (univ.erase (S i).2).inf' univ_nontrivial.erase_nonempty (hd κ (S i).1) -
              hd κ (S i).1 (S i).2 ≤ θ * T).card : ℝ) +
          Fintype.card L * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log ((N + 1) * ((T : ℝ) * Fintype.card K) ^ N / δ) / (2 * m)) := by sorry

end FoundationsML.MultiClass
