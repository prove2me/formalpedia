-- Prove2me | Theorems.hex_01.hex_aa.Thm_FoundationsML_ModelSelection_holdout_selection_error_hoeffding
-- name    : FoundationsML.ModelSelection.holdout_selection_error_hoeffding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:00:57.789009+00:00
-- url     : https://prove2.me/theorems/01aa5931-0aa1-59d9-ae6a-3e4f8a34f3e6
-- title:
--   Hold-out selection between two hypotheses: $\mathbb P[\widehat R_S(h_2)\le\widehat R_S(h_1)]\le e^{-m\Delta^2/2}$
-- statement:
--   Hold-out validation picks the better of two hypotheses with exponentially small error probability in the size of the validation sample.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target and $h_1,h_2$ two hypotheses with measurable disagreement sets $\{h_j\ne c\}$. Suppose $R(h_1)<R(h_2)$ and put $\Delta=R(h_2)-R(h_1)>0$. Let $S\sim D^m$ with $m\ge1$ be a validation sample, independent of how $h_1,h_2$ were chosen. Then
--   $$\mathop{\mathbb P}_{S\sim D^m}\big[\widehat R_S(h_2)\le\widehat R_S(h_1)\big]\le\exp\Big(-\frac{m\Delta^2}{2}\Big).$$
--
--   This is the basic step of cross-validation (Section 4.4): the candidate with the smallest validation error, as in Eq. (4.7), is selected. With two candidates whose true errors differ by $\Delta$, the validation step prefers the worse one only with probability $e^{-m\Delta^2/2}$, where $m=\alpha m_{\text{total}}$ is the size of the validation sample.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation selection rule, Eq. 4.7), pp. 68-69; Hoeffding's inequality (Theorem D.2)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Hold-out model selection between two hypotheses (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4, Eq. (4.7), pp. 68–69): if
`R(h₁) < R(h₂)`, the validation sample `S ∼ D^m` fails to prefer `h₁` (i.e. `R̂_S(h₂) ≤ R̂_S(h₁)`)
with probability at most `exp(−m (R(h₂) − R(h₁))² / 2)`. -/
theorem holdout_selection_error_hoeffding {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h₁ h₂ : X → Y) (hA₁ : MeasurableSet {x | h₁ x ≠ c x})
    (hA₂ : MeasurableSet {x | h₂ x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (hlt : GeneralizationError D c h₁ < GeneralizationError D c h₂) :
    (Measure.pi (fun _ : Fin m => D)
        {S | EmpiricalError S c h₂ ≤ EmpiricalError S c h₁}).toReal ≤
      Real.exp (-(m * (GeneralizationError D c h₂ - GeneralizationError D c h₁) ^ 2 / 2)) := by sorry

end FoundationsML.ModelSelection
