-- Prove2me | Theorems.hex_41.hex_4b.Thm_FoundationsML_ModelSelection_cv_vs_srm_least_index_linked
-- name    : FoundationsML.ModelSelection.cv_vs_srm_least_index_linked
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:32:04.047019+00:00
-- url     : https://prove2.me/theorems/414b7905-b1eb-464a-92d1-d3262310a819
-- title:
--   Theorem 4.4 as printed, with k(h_CV): false even with linked selectors
-- statement:
--   Theorem 4.4 (cross-validation versus SRM) **as printed**, with $k(h_S^{CV})$, in the most favourable reading of the selection rules. **This statement is false**; it is published so that the gap in the source can be recorded formally (see the disproof).
--
--   The setting is that of `cv_vs_srm_selected_index`. A nested family $(H_k)_{k\ge1}$ of measurable $\{-1,+1\}$-valued hypothesis sets is given, together with ERM candidates $h_{S_1,k}\in H_k$ on the training sample $S_1$. Cross-validation selects an index $k^{CV}$ and returns $h_S^{CV}=h_{S_1,k^{CV}}$, a candidate with least empirical error on the validation sample $S_2$. The SRM hypothesis $h_{S_1}^{SRM}$ equals the ERM candidate of its own index $k(h_{S_1}^{SRM})$. The claimed bound is the book's: with probability at least $1-\delta$,
--   $$R(h_S^{CV})-R(h_{S_1}^{SRM})\le2\sqrt{\frac{\log\max\big(k(h_S^{CV}),k(h_{S_1}^{SRM})\big)}{\alpha m}}+2\sqrt{\frac{\log\frac4\delta}{2\alpha m}},$$
--   where $k(h)$ is the least index $k$ with $h\in H_k$.
--
--   It differs from the correct, proved version only in using $k(h_S^{CV})$ instead of the selected index $k^{CV}$. Because $k(h_S^{CV})$ can be much smaller than $k^{CV}$ when ERM solutions are not unique, the union bound in the book's proof does not cover it.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Theorem 4.4, p. 69

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.4 as printed (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, p. 69), i.e. with `k(h_S^CV)` the least index of a set containing `h_S^CV`, even
with the cross-validation index made explicit and the SRM hypothesis linked to the ERM candidate
of its index. (This version is false; see `cv_vs_srm_selected_index`.) -/
theorem cv_vs_srm_least_index_linked {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m m1 m2 : ℕ) (hm : 0 < m) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm1 : (m1 : ℝ) = (1 - α) * m) (hm2 : (m2 : ℝ) = α * m)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hCV : (Fin m1 → X) → (Fin m2 → X) → (X → ℝ))
    (hSRM1 : (Fin m1 → X) → (X → ℝ))
    (hERMk : (Fin m1 → X) → ℕ → (X → ℝ))
    (hERMk_mem : ∀ S1 k, 1 ≤ k → hERMk S1 k ∈ Hk k)
    (hERMk_min : ∀ S1 k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hERMk S1 k) ≤ EmpiricalError S1 c h)
    (kCV : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkCV : ∀ S1 S2, 1 ≤ kCV S1 S2 ∧ hCV S1 S2 = hERMk S1 (kCV S1 S2))
    (hCV_min : ∀ S1 S2, ∀ k, 1 ≤ k →
      EmpiricalError S2 c (hCV S1 S2) ≤ EmpiricalError S2 c (hERMk S1 k))
    (hSRM1_mem : ∀ S1, ∃ k, 1 ≤ k ∧ hSRM1 S1 ∈ Hk k)
    (hSRM1_eq : ∀ S1, hSRM1 S1 = hERMk S1 (LeastIndex Hk (hSRM1 S1)))
    (hSRM1_min : ∀ S1, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S1 c (hSRM1 S1) +
          RademacherComplexity D (Hk (LeastIndex Hk (hSRM1 S1))) m1 +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM1 S1)) / m1) ≤
        EmpiricalError S1 c h + RademacherComplexity D (Hk k) m1 + Real.sqrt (Real.log k / m1))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
      {p : (Fin m1 → X) × (Fin m2 → X) |
        GeneralizationError D c (hCV p.1 p.2) - GeneralizationError D c (hSRM1 p.1) ≤
          2 * Real.sqrt (Real.log
              (max (LeastIndex Hk (hCV p.1 p.2)) (LeastIndex Hk (hSRM1 p.1))) / (α * m)) +
          2 * Real.sqrt (Real.log (4 / δ) / (2 * α * m))}).toReal := by sorry

end FoundationsML.ModelSelection
