-- Prove2me | Theorems.hex_1b.hex_31.Thm_FoundationsML_ModelSelection_rademacher_complexity_neg
-- name    : FoundationsML.ModelSelection.rademacher_complexity_neg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:03:57.56016+00:00
-- url     : https://prove2.me/theorems/1b31baf4-edc7-51b7-8a74-f7e871d23476
-- title:
--   Rademacher complexity is invariant under negation: $\mathfrak R_m(-H)=\mathfrak R_m(H)$
-- statement:
--   Rademacher complexity is invariant under negation of the class.
--
--   Let $D$ be a distribution on a measurable space $X$, let $m\in\mathbb N$, and let $H$ be any set of real-valued functions on $X$. Write $-H=\{-h:h\in H\}$. Then for every sample $S\in X^m$,
--   $$\widehat{\mathfrak R}_S(-H)=\widehat{\mathfrak R}_S(H),$$
--   and consequently
--   $$\mathfrak R_m(-H)=\mathfrak R_m(H).$$
--
--   The Rademacher vector $\sigma$ is uniformly distributed on $\{\pm1\}^m$, so $\sigma$ and $-\sigma$ have the same distribution. Moreover $\sum_i\sigma_i(-h)(x_i)=\sum_i(-\sigma_i)h(x_i)$. This symmetry is what makes the uniform bound of Theorem 3.5 two-sided. In the proof of the SRM guarantee (Theorem 4.2), the lower-deviation bound for a fixed hypothesis $h$ is obtained by applying the upper-deviation bound to the negated class $\{-h\}$.
--
--   **Formalization Note.** No boundedness or measurability is needed: the identity holds termwise after reindexing the finite sum over sign vectors by the involution $\sigma\mapsto-\sigma$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Definitions 3.1-3.2 (pp. 30-31) and the two-sided form of Theorem 3.3; used via {-h} in the proof of Theorem 4.2, p. 67

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Rademacher complexity is invariant under negating every function of the class (Mohri,
Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Definitions 3.1-3.2):
`R̂_S(-H) = R̂_S(H)` and `R_m(-H) = R_m(H)`, by the symmetry `σ ↦ -σ` of the Rademacher
variables. -/
theorem rademacher_complexity_neg {X : Type*} [MeasurableSpace X] (D : Measure X) (m : ℕ) (H : Set (X → ℝ)) :
    (∀ S : Fin m → X, EmpiricalRademacherComplexity ((fun h x => -h x) '' H) S =
      EmpiricalRademacherComplexity H S) ∧
    RademacherComplexity D ((fun h x => -h x) '' H) m = RademacherComplexity D H m := by sorry

end FoundationsML.ModelSelection
