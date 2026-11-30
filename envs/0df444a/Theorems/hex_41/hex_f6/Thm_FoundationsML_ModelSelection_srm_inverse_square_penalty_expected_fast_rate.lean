-- Prove2me | Theorems.hex_41.hex_f6.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_expected_fast_rate
-- name    : FoundationsML.ModelSelection.srm_inverse_square_penalty_expected_fast_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:43:33.139269+00:00
-- url     : https://prove2.me/theorems/41f681ed-58a2-5443-a5aa-b74fd9c85149
-- title:
--   SRM with $\log k$ penalty in expectation: $\mathbb E[R(h_{\hat k})]\le2R(h_k)+\frac2m\log\frac{\pi^2k^2}6$
-- statement:
--   An in-expectation guarantee for structural risk minimization over a sequence of candidates, with the penalty $\log k$ that the union bound of Theorem 4.2 attaches to the $k$-th index, entering at the fast rate.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_1,h_2,\dots$ hypotheses with measurable disagreement sets. For example, $h_k$ may be a fixed representative of the $k$-th hypothesis set $H_k$, or the ERM solution over $H_k$ computed on an independent training sample. For samples $S\sim D^m$, $m\ge1$, let $\hat k(S)\ge1$ be a measurable minimizer of the penalized empirical error:
--   $$\widehat R_S(h_{\hat k})+\frac1m\log\frac{\pi^2\hat k^2}{6}\le\widehat R_S(h_k)+\frac1m\log\frac{\pi^2k^2}{6}\quad\text{for all }k\ge1 .$$
--   Then for every $k\ge1$,
--   $$\mathbb E_S\big[R(h_{\hat k(S)})\big]\le2\,R(h_k)+\frac2m\log\frac{\pi^2k^2}{6}.$$
--
--   The weights $\frac{6}{\pi^2k^2}$ are those of the union bound in the proof of Theorem 4.2; they sum to $1$ by $\sum_{k\ge1}k^{-2}=\pi^2/6$. The resulting penalty $\frac1m\log\frac{\pi^2k^2}6=O(\log k/m)$ is the fast-rate analogue of the book's $\sqrt{\log k/m}$. The guarantee is the instance $w_k=6/(\pi^2k^2)$ of the prior-weighted expected SRM bound.
--
--   **Formalization Note.** Measurability of the selection rule is assumed so that $S\mapsto R(h_{\hat k(S)})$ is a random variable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the inverse-square weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected fast-rate guarantee for penalized selection over a sequence `h_1, h_2, …` with the
inverse-square weights of Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Section 4.3, SRM objective (4.4) and the proof of Theorem 4.2, pp. 65-67):
if `sel` measurably minimizes `R̂_S(h_k) + log(π² k² / 6)/m` over `k ≥ 1`, then
`E[R(h_sel)] ≤ 2 R(h_k) + 2 log(π² k² / 6)/m` for every `k ≥ 1`. -/
theorem srm_inverse_square_penalty_expected_fast_rate {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel_meas : Measurable sel)
    (hsel1 : ∀ S, 1 ≤ sel S)
    (hopt : ∀ S k, 1 ≤ k →
      EmpiricalError S c (h (sel S)) + Real.log (Real.pi ^ 2 * (sel S : ℝ) ^ 2 / 6) / m ≤
        EmpiricalError S c (h k) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ S, GeneralizationError D c (h (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      2 * GeneralizationError D c (h k) + 2 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m := by sorry

end FoundationsML.ModelSelection
