-- Prove2me | Theorems.hex_48.hex_be.Thm_FoundationsML_ModelSelection_srm_all_classes_event_pointwise_separable
-- name    : FoundationsML.ModelSelection.srm_all_classes_event_pointwise_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:12.579821+00:00
-- url     : https://prove2.me/theorems/48bee8df-c8f6-4276-8a9d-08303c0461d8
-- title:
--   SRM simultaneous deviation bound over all classes (Eq. 4.5)
-- statement:
--   The simultaneous penalized uniform deviation bound for a countable family of hypothesis classes (Eq. 4.5).
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target, and let $(H_k)_{k\ge1}$ be sets of measurable $\{-1,+1\}$-valued hypotheses, each pointwise separable. Some classes may be empty. Let $m\ge1$ and $\varepsilon>0$. Then the event
--   $$\Big\{S:\ \forall k\ge1,\ \forall h\in H_k,\ R(h)\le\widehat R_S(h)+\mathfrak R_m(H_k)+\frac\varepsilon2+\sqrt{\frac{\log k}{m}}\Big\}$$
--   is measurable, and its complement has probability at most
--   $$\sum_{k\ge1}\frac{e^{-m\varepsilon^2/2}}{k^2}\le2e^{-m\varepsilon^2/2}.$$
--
--   This is Eq. (4.5) in the proof of the SRM guarantee (Theorem 4.2): the price for controlling all classes at once is the penalty $\sqrt{\log k/m}$ on the $k$-th class, together with a constant factor $2$ in the failure probability. Combined with Hoeffding's inequality for a fixed comparison hypothesis, it yields the theorem.
--
--   **Formalization Note.** Pointwise separability (`hsep`) is the measurability condition under which the Rademacher bound holds for each class; see `binary_uniform_deviation_pointwise`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67, Eq. (4.5)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Eq. (4.5) in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, p. 67): for pointwise-separable binary classes `H_k`, with
probability at least `1 - 2 exp(-m ε²/2)`, every class satisfies its penalized uniform deviation
bound `R(h) ≤ R̂_S(h) + R_m(H_k) + ε/2 + sqrt(log k / m)` simultaneously. -/
theorem srm_all_classes_event_pointwise_separable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))} ∧
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))}ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * ε ^ 2 / 2))) := by sorry

end FoundationsML.ModelSelection
