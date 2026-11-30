-- Prove2me | Theorems.hex_31.hex_44.Thm_FoundationsML_ModelSelection_srm_inverse_square_penalty_one_plus_eps_bound
-- name    : FoundationsML.ModelSelection.srm_inverse_square_penalty_one_plus_eps_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:42:05.198138+00:00
-- url     : https://prove2.me/theorems/31448f85-e670-528d-9808-8bc599681f04
-- title:
--   SRM with $\log k$ penalty, high probability, constant $(1+\varepsilon)^2$
-- statement:
--   A high-probability guarantee for structural risk minimization over a sequence of candidates, with a confidence-free penalty of order $\log k/m$ and multiplicative constant arbitrarily close to $1$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $h_1,h_2,\dots$ hypotheses with measurable disagreement sets. Fix $0<\varepsilon\le1$. For samples $S\sim D^m$, $m\ge1$, let $\hat k(S)\ge1$ minimize
--   $$\widehat R_S(h_k)+\frac{1+\varepsilon}{2\varepsilon m}\log\frac{\pi^2k^2}{6}$$
--   over $k\ge1$. Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $k\ge1$,
--   $$R(h_{\hat k})\le(1+\varepsilon)^2R(h_k)+\frac{(1+\varepsilon)(3+\varepsilon)}{2\varepsilon m}\log\frac{\pi^2k^2}{3\delta}.$$
--
--   This is the fast-rate analogue of the SRM learning guarantee (Theorem 4.2) for a sequence of candidates, with the same weights $\frac6{\pi^2k^2}$ in the union bound. The multiplicative constant tends to $1$ as $\varepsilon\to0$, and the additive terms are of order $\log(k/\delta)/(\varepsilon m)$ rather than $\sqrt{\log(k/\delta)/m}$. For $\varepsilon=1$ compare `srm_inverse_square_penalty_factor_three_bound`, which has the constant $3$.
--
--   **Formalization Note.** The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and the inverse-square weighted union bound in the proof of Theorem 4.2, pp. 65-67; exponential-moment bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- High-probability oracle inequality with constant `(1 + ε)²` for penalized selection over a sequence
`h_1, h_2, …` with the inverse-square weights of Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.3, SRM objective (4.4) and the proof of
Theorem 4.2, pp. 65-67): for `0 < ε ≤ 1`, if `sel` minimizes `R̂_S(h_k) + (1+ε) log(π² k²/6)/(2ε m)`,
then with probability at least `1 − δ`,
`R(h_sel) ≤ (1+ε)² R(h_k) + (1+ε)(3+ε) log(π² k²/(3δ))/(2ε m)` for all `k ≥ 1`. -/
theorem srm_inverse_square_penalty_one_plus_eps_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (sel : (Fin m → X) → ℕ) (hsel1 : ∀ S, 1 ≤ sel S)
    (hopt : ∀ S k, 1 ≤ k →
      EmpiricalError S c (h (sel S)) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (sel S : ℝ) ^ 2 / 6) / (2 * ε * m) ≤
        EmpiricalError S c (h k) + (1 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ k : ℕ, 1 ≤ k → GeneralizationError D c (h (sel S)) ≤
          (1 + ε) ^ 2 * GeneralizationError D c (h k) +
            (1 + ε) * (3 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / (3 * δ)) / (2 * ε * m)}).toReal := by sorry

end FoundationsML.ModelSelection
