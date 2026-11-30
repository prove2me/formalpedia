-- Prove2me | Theorems.hex_14.hex_52.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_expected_one_plus_eps
-- name    : FoundationsML.ModelSelection.srm_inverse_square_penalty_expected_one_plus_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:31:45.60841+00:00
-- url     : https://prove2.me/theorems/1452b8dc-d116-501b-add9-6ee8c37adf92
-- title:
--   SRM with $\log k$ penalty in expectation, constant $1+\varepsilon$
-- statement:
--   An in-expectation guarantee for structural risk minimization over a sequence of candidates, with a penalty of order $\log k/m$ and multiplicative constant arbitrarily close to $1$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_1,h_2,\dots$ hypotheses with measurable disagreement sets. Fix $\varepsilon>0$. For samples $S\sim D^m$, $m\ge1$, let $\hat k(S)\ge1$ be a measurable minimizer of
--   $$\widehat R_S(h_k)+\frac{1+\varepsilon}{2\varepsilon m}\log\frac{\pi^2k^2}{6}$$
--   over $k\ge1$. Then for every $k\ge1$,
--   $$\mathbb E_S\big[R(h_{\hat k(S)})\big]\le(1+\varepsilon)\,R(h_k)+\frac{(1+\varepsilon)^2}{2\varepsilon m}\log\frac{\pi^2k^2}{6}.$$
--
--   The weights $\frac6{\pi^2k^2}$ are those of the union bound in the proof of Theorem 4.2. The penalty is the fast-rate analogue of the book's $\sqrt{\log k/m}$, scaled to the target constant $1+\varepsilon$. For $\varepsilon=1$ this is `srm_inverse_square_penalty_expected_fast_rate`.
--
--   **Formalization Note.** Measurability of the selection rule is assumed so that $S\mapsto R(h_{\hat k(S)})$ is a random variable.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the inverse-square weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected oracle inequality with constant `1 + ε` for penalized selection over a sequence
`h_1, h_2, …` with the inverse-square weights of Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.3, SRM objective (4.4) and the proof of
Theorem 4.2, pp. 65-67): if `sel` measurably minimizes `R̂_S(h_k) + (1+ε) log(π² k²/6)/(2ε m)` over
`k ≥ 1`, then `E[R(h_sel)] ≤ (1+ε) R(h_k) + (1+ε)² log(π² k²/6)/(2ε m)` for every `k ≥ 1`. -/
theorem srm_inverse_square_penalty_expected_one_plus_eps {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel_meas : Measurable sel)
    (hsel1 : ∀ S, 1 ≤ sel S) (ε : ℝ) (hε : 0 < ε)
    (hopt : ∀ S k, 1 ≤ k →
      EmpiricalError S c (h (sel S)) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (sel S : ℝ) ^ 2 / 6) / (2 * ε * m) ≤
        EmpiricalError S c (h k) + (1 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m))
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ S, GeneralizationError D c (h (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (1 + ε) * GeneralizationError D c (h k) +
        (1 + ε) ^ 2 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m) := by sorry

end FoundationsML.ModelSelection
