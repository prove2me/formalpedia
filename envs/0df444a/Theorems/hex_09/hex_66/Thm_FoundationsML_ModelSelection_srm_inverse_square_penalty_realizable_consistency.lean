-- Prove2me | Theorems.hex_09.hex_66.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_realizable_consistency
-- name    : FoundationsML.ModelSelection.srm_inverse_square_penalty_realizable_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:27.717903+00:00
-- url     : https://prove2.me/theorems/09660da1-260b-5080-8d33-bdd2998ed33c
-- title:
--   Realizable consistency of SRM with $\log k$ penalty: $\mathbb E[R(h_{\hat k_m})]\to0$
-- statement:
--   A consistency statement for structural risk minimization over a sequence of candidates: in the realizable case, the penalized selection rule with the $\log k$ penalty of Theorem 4.2 has expected error tending to zero, at rate $O(1/m)$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_1,h_2,\dots$ hypotheses with measurable disagreement sets. For each sample size $m$, let $\hat k_m(S)\ge1$ be a measurable function of $S\sim D^m$ minimizing the penalized empirical error
--   $$\widehat R_S(h_k)+\frac1m\log\frac{\pi^2k^2}{6}$$
--   over $k\ge1$. Suppose some candidate $h_{k_0}$, $k_0\ge1$, is perfect: $R(h_{k_0})=0$. Then
--   $$\lim_{m\to\infty}\mathbb E_{S\sim D^m}\big[R(h_{\hat k_m(S)})\big]=0 .$$
--   More precisely, $\mathbb E[R(h_{\hat k_m})]\le\frac2m\log\frac{\pi^2k_0^2}6$ for all $m\ge1$.
--
--   The selection rule does not know $k_0$; the penalty adapts to the unknown index of a perfect candidate, and pays only $O(\log k_0/m)$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and Theorem 4.2, pp. 65-67 (realizable case of the expected fast-rate bound)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

open Filter Topology

namespace FoundationsML.ModelSelection

/-- Consistency of penalized selection with the `log k` penalty in the realizable case
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.3,
SRM objective (4.4) and Theorem 4.2, pp. 65-67): if some candidate `h_{k₀}` has zero generalization
error, the expected error of the selected candidate tends to `0` as the sample size grows. -/
theorem srm_inverse_square_penalty_realizable_consistency {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (sel : (m : ℕ) → (Fin m → X) → ℕ) (hsel_meas : ∀ m, Measurable (sel m))
    (hsel1 : ∀ m S, 1 ≤ sel m S)
    (hopt : ∀ m (S : Fin m → X) k, 1 ≤ k →
      EmpiricalError S c (h (sel m S)) + Real.log (Real.pi ^ 2 * (sel m S : ℝ) ^ 2 / 6) / m ≤
        EmpiricalError S c (h k) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m)
    (k0 : ℕ) (hk0 : 1 ≤ k0) (hzero : GeneralizationError D c (h k0) = 0) :
    Tendsto (fun m : ℕ => ∫ S, GeneralizationError D c (h (sel m S))
      ∂(Measure.pi (fun _ : Fin m => D))) atTop (𝓝 0) := by sorry

end FoundationsML.ModelSelection
