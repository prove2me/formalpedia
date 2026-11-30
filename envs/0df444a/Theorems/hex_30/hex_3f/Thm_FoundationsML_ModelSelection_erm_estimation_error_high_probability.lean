-- Prove2me | Theorems.hex_30.hex_3f.Thm_FoundationsML_ModelSelection_erm_estimation_error_high_probability
-- name    : FoundationsML.ModelSelection.erm_estimation_error_high_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:18:55.713839+00:00
-- url     : https://prove2.me/theorems/303fac49-1b9d-5a6d-807b-4b5d8187e75a
-- title:
--   ERM: w.p. $\ge1-\delta$, $R(h^{\rm ERM}_S)-\inf_HR\le2\mathfrak R_m(H)+2\sqrt{\log(2/\delta)/(2m)}$
-- statement:
--   With high probability the estimation error of ERM is small (Section 4.2).
--
--   Let $D$ be a distribution on $\mathcal X$ and $c:\mathcal X\to\{-1,+1\}$ a measurable target. Let $H$ be a nonempty, pointwise separable set of measurable hypotheses $h:\mathcal X\to\{-1,+1\}$ with Rademacher complexity $\mathfrak R_m(H)$, where $m\ge1$. Let $S\mapsto h^{\rm ERM}_S\in H$ be any empirical risk minimizer. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$,
--   $$R(h^{\rm ERM}_S)-\inf_{h\in H}R(h)\ \le\ 2\,\mathfrak R_m(H)+2\sqrt{\frac{\log(2/\delta)}{2m}}.$$
--
--   After Proposition 4.1 the book observes that the right-hand side of (4.3) can be bounded with the generalization bounds of Chapter 3. Thus, when $H$ has a favorable Rademacher complexity, the estimation error of ERM is small with high probability for large samples. This theorem is the high-probability form of that statement. The tail form is `erm_estimation_error_tail_bound`.
--
--   **Formalization Note** The probability is the outer measure of the event, so no measurability of $S\mapsto h^{\rm ERM}_S$ is required.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.2, Proposition 4.1 and the remark following it (pp. 62-63); Theorem 3.5 (p. 33)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- High-probability estimation-error bound for ERM (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.2, p. 63): for a `{−1,+1}`-valued,
pointwise separable `H`, any empirical risk minimizer, and `δ ∈ (0,1)`, with probability at least
`1 − δ` (outer measure) over `S ∼ D^m`,
`R(h_S^{ERM}) − inf_{h∈H} R(h) ≤ 2 R_m(H) + 2 sqrt(log(2/δ)/(2m))`. -/
theorem erm_estimation_error_high_probability {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (erm : (Fin m → X) → (X → ℝ)) (herm_mem : ∀ S, erm S ∈ H)
    (herm_min : ∀ S, ∀ h ∈ H, EmpiricalError S c (erm S) ≤ EmpiricalError S c h)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        GeneralizationError D c (erm S) - sInf (GeneralizationError D c '' H) ≤
          2 * RademacherComplexity D H m + 2 * Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.ModelSelection
