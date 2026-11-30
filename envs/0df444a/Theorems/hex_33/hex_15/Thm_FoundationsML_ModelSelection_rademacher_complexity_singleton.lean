-- Prove2me | Theorems.hex_33.hex_15.Thm_FoundationsML_ModelSelection_rademacher_complexity_singleton
-- name    : FoundationsML.ModelSelection.rademacher_complexity_singleton
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:05:19.827878+00:00
-- url     : https://prove2.me/theorems/3315b09b-749d-4521-91c1-8fae507eddd1
-- title:
--   Rademacher complexity of a singleton class is zero
-- statement:
--   The Rademacher complexity of a class consisting of a single function is zero.
--
--   Let $D$ be a distribution on a measurable space $X$, let $m\in\mathbb N$, and let $g:X\to\mathbb R$ be any function. Then
--   $$\mathfrak R_m(\{g\})=\mathbb E_{S\sim D^m}\,\mathbb E_\sigma\Big[\frac1m\sum_{i=1}^m\sigma_i\,g(x_i)\Big]=0.$$
--
--   For a singleton the supremum is trivial, and the remaining linear form in the Rademacher variables has mean zero. As a consequence, the uniform deviation bound of Theorem 3.5 applied to a singleton $\{h\}$ reduces to Hoeffding's inequality for the fixed hypothesis $h$. This is how the comparison hypothesis is controlled in the proof of the SRM guarantee (Theorem 4.2).
--
--   **Formalization Note.** The Rademacher complexity is the platform definition `RademacherComplexity` (Definition 3.2 of the source). No integrability or boundedness of $g$ is needed, because the empirical complexity is identically $0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Definitions 3.1-3.2 (pp. 30-31); used for the fixed-hypothesis step in the proof of Theorem 4.2, Section 4.3, p. 67

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The Rademacher complexity of a singleton class vanishes (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Definition 3.2). Applying the uniform
Rademacher bound (Theorem 3.5) to `{h}` recovers Hoeffding's bound for a fixed hypothesis, as
in the proof of Theorem 4.2, p. 67. -/
theorem rademacher_complexity_singleton {X : Type*} [MeasurableSpace X] (D : Measure X) (m : ℕ) (g : X → ℝ) :
    RademacherComplexity D {g} m = 0 := by sorry

end FoundationsML.ModelSelection
