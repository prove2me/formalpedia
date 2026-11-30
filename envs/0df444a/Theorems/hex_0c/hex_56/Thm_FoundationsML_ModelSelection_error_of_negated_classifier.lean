-- Prove2me | Theorems.hex_0c.hex_56.Thm_FoundationsML_ModelSelection_error_of_negated_classifier
-- name    : FoundationsML.ModelSelection.error_of_negated_classifier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:07:51.547054+00:00
-- url     : https://prove2.me/theorems/0c568631-bd54-5dd7-8946-fcb93244307e
-- title:
--   Errors of a negated binary classifier: $R(-h)=1-R(h)$, $\widehat R_S(-h)=1-\widehat R_S(h)$
-- statement:
--   Generalization and empirical errors of the negation of a binary classifier.
--
--   Let $D$ be a probability distribution on a measurable space $X$, and let $c,h:X\to\{-1,+1\}$ be measurable (the target and a hypothesis). Then the classifier $-h$ satisfies
--   $$R(-h)=1-R(h),$$
--   and, for every sample $S=(x_1,\dots,x_m)$ with $m\ge1$,
--   $$\widehat R_S(-h)=1-\widehat R_S(h).$$
--
--   Because labels are $\pm1$, $-h$ errs exactly where $h$ is correct. In the proof of the SRM guarantee (Theorem 4.2), this identity converts the one-sided uniform bound $R(g)\le\widehat R_S(g)+\cdots$, applied to $g=-h$, into the reverse bound $\widehat R_S(h)\le R(h)+\cdots$ needed for the fixed comparison hypothesis $h$.
--
--   **Formalization Note.** $R$ and $\widehat R_S$ are the platform definitions `GeneralizationError` (the $D$-measure of the disagreement set) and `EmpiricalError` (the fraction of disagreeing sample points).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67 (Hoeffding step for a fixed hypothesis via the class {-h})

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Errors of the negated binary classifier: `R(-h) = 1 - R(h)` and `R̂_S(-h) = 1 - R̂_S(h)`.
Used in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, p. 67) to turn the upper-deviation bound for `{-h}` into the lower-deviation
(Hoeffding) bound for the fixed comparison hypothesis `h`. -/
theorem error_of_negated_classifier {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hcm : Measurable c) (hhm : Measurable h) :
    GeneralizationError D c (fun x => -h x) = 1 - GeneralizationError D c h ∧
    ∀ (m : ℕ), 0 < m → ∀ S : Fin m → X,
      EmpiricalError S c (fun x => -h x) = 1 - EmpiricalError S c h := by sorry

end FoundationsML.ModelSelection
