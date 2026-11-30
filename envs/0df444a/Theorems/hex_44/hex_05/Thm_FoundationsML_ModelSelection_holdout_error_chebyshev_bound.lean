-- Prove2me | Theorems.hex_44.hex_05.Thm_FoundationsML_ModelSelection_holdout_error_chebyshev_bound
-- name    : FoundationsML.ModelSelection.holdout_error_chebyshev_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:24:12.803278+00:00
-- url     : https://prove2.me/theorems/4405c251-7407-5a25-930f-9d501c619f9e
-- title:
--   Chebyshev bound for a hold-out error: $\mathbb P[|\widehat R_S(h)-R(h)|\ge\varepsilon]\le R(1-R)/(m\varepsilon^2)\le1/(4m\varepsilon^2)$
-- statement:
--   A distribution-free Chebyshev bound for the error of a fixed hypothesis measured on a held-out fold.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target and $h$ a hypothesis with measurable disagreement set $\{h\ne c\}$. Let $S\sim D^m$ with $m\ge1$, and write $R(h)$ for the generalization error and $\widehat R_S(h)$ for the empirical error on $S$. Then for every $\varepsilon>0$,
--   $$\mathop{\mathbb P}_{S\sim D^m}\Big[\big|\widehat R_S(h)-R(h)\big|\ge\varepsilon\Big]\le\frac{R(h)\big(1-R(h)\big)}{m\varepsilon^2}\le\frac{1}{4m\varepsilon^2}.$$
--
--   This makes quantitative the variance discussion of $n$-fold cross-validation in Section 4.5. A fold of size $m_i=m/n$ estimates the error of $h_i$ to accuracy $\varepsilon$ with failure probability at most $n/(4m\varepsilon^2)$, which grows with the number of folds. The first bound is sharper than Hoeffding's when $R(h)$ is close to $0$ or $1$ and $\varepsilon$ is moderate.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.5 (n-fold cross-validation, variance discussion), p. 71; Chebyshev inequality (Theorem C.3 in Appendix C)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Chebyshev confidence bound for a hold-out (fold) error estimate (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.5, p. 71): for a fixed
hypothesis `h`, a fold `S ∼ D^m` and `ε > 0`,
`P[|R̂_S(h) − R(h)| ≥ ε] ≤ R(h)(1 − R(h))/(m ε²) ≤ 1/(4 m ε²)`. -/
theorem holdout_error_chebyshev_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) (hA : MeasurableSet {x | h x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      GeneralizationError D c h * (1 - GeneralizationError D c h) / (m * ε ^ 2) ∧
    (Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |EmpiricalError S c h - GeneralizationError D c h|}).toReal ≤
      1 / (4 * m * ε ^ 2) := by sorry

end FoundationsML.ModelSelection
