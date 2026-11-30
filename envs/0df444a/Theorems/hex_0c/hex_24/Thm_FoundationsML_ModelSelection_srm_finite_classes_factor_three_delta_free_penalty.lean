-- Prove2me | Theorems.hex_0c.hex_24.Thm_FoundationsML_ModelSelection_srm_finite_classes_factor_three_delta_free_penalty
-- name    : FoundationsML.ModelSelection.srm_finite_classes_factor_three_delta_free_penalty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:49.356467+00:00
-- url     : https://prove2.me/theorems/0c24587c-a2b3-59ec-8ef3-db11b818a413
-- title:
--   Fast-rate SRM for finite classes, $\delta$-free penalty: $R(h_{\mathrm{SRM}})\le3R(h)+\frac6m\log\frac{\pi^2k^2|H_k|}{3}+\frac6m\log\frac1\delta$
-- statement:
--   A fast-rate SRM learning guarantee for countably many finite hypothesis sets in which, as in the book's SRM objective (4.4), the penalty does not depend on the confidence parameter $\delta$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. For each $k\ge1$ let $H_k=\{g_{k,0},\dots,g_{k,N_k-1}\}$ be a finite hypothesis set with $N_k$ elements, each with a measurable disagreement set. For a sample size $m\ge1$ define the penalty
--   $$\mathrm{pen}(k)=\frac1m\log\frac{\pi^2k^2N_k}{3}.$$
--   Let $h_{\mathrm{SRM}}(S)\in H_{k_{\mathrm{sel}}(S)}$, with $k_{\mathrm{sel}}(S)\ge1$, minimize the SRM objective:
--   $$\widehat R_S(h_{\mathrm{SRM}})+\mathrm{pen}(k_{\mathrm{sel}})\le\widehat R_S(h)+\mathrm{pen}(k)\quad\text{for all }k\ge1,\ h\in H_k .$$
--   Then for every $\delta>0$, with probability at least $1-\delta$ over $S\sim D^m$, for all $k\ge1$ and $h\in H_k$,
--   $$R(h_{\mathrm{SRM}})\le3\,R(h)+\frac6m\log\frac{\pi^2k^2N_k}{3}+\frac6m\log\frac1\delta .$$
--
--   As in Theorem 4.2, the algorithm is fixed once and for all, and the guarantee holds at every confidence level, with the $\delta$-dependence in a separate additive term. The deviation terms are of order $\log(kN_k/\delta)/m$, not square roots, at the price of the multiplicative constant $3$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) (confidence-free penalty) and Theorem 4.2, pp. 65-66; exponential-moment (Chernoff) bounds of Appendix D for finite hypothesis sets

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate SRM guarantee for a countable union of finite hypothesis sets with a confidence-free
penalty, as in the SRM objective (4.4) (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.3, eq. (4.4) and Theorem 4.2, pp. 65-66): if `h_SRM` minimizes
`R̂_S(h) + log(π² k² |H_k| / 3)/m`, then for every `δ > 0`, with probability at least `1 − δ`,
`R(h_SRM) ≤ 3 R(h) + 6 log(π² k² |H_k| / 3)/m + 6 log(1/δ)/m` for all `k ≥ 1`, `h ∈ H_k`. -/
theorem srm_finite_classes_factor_three_delta_free_penalty {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (N : ℕ → ℕ) (g : (k : ℕ) → Fin (N k) → X → Y)
    (hA : ∀ k j, MeasurableSet {x | g k j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (ksel : (Fin m → X) → ℕ) (hsel : (Fin m → X) → X → Y) (hk1 : ∀ S, 1 ≤ ksel S)
    (hmem : ∀ S, ∃ j, hsel S = g (ksel S) j)
    (hopt : ∀ S k (j : Fin (N k)), 1 ≤ k →
      EmpiricalError S c (hsel S) +
          Real.log (Real.pi ^ 2 * (ksel S : ℝ) ^ 2 * N (ksel S) / 3) / m ≤
        EmpiricalError S c (g k j) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / 3) / m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ k : ℕ, 1 ≤ k → ∀ j : Fin (N k), GeneralizationError D c (hsel S) ≤
          3 * GeneralizationError D c (g k j) +
            6 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / 3) / m +
            6 * Real.log (1 / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
