-- Prove2me | Theorems.hex_0a.hex_8f.Thm_FoundationsML_ModelSelection_srm_all_classes_event_measurable
-- name    : FoundationsML.ModelSelection.srm_all_classes_event_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:05.718613+00:00
-- url     : https://prove2.me/theorems/0a8f88ee-4c24-4612-96fc-000b9216ad78
-- title:
--   SRM simultaneous deviation bound over all classes (Eq. 4.5, measurable suprema)
-- statement:
--   The simultaneous penalized uniform deviation bound over all classes (Eq. 4.5), under measurability of the deviation suprema.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target, and let $(H_k)_{k\ge1}$ be sets of measurable $\{-1,+1\}$-valued hypotheses, some possibly empty. Let $m\ge1$, and assume that for every $k$ the following three maps are measurable:
--   $$S\mapsto\widehat{\mathfrak R}_S(H_k),\qquad S\mapsto\sup_{h\in H_k}\big(R(h)-\widehat R_S(h)\big),\qquad(S,S')\mapsto\sup_{h\in H_k}\big(\widehat R_{S'}(h)-\widehat R_S(h)\big).$$
--   Then for every $\varepsilon>0$ the event
--   $$\Big\{S:\ \forall k\ge1,\ \forall h\in H_k,\ R(h)\le\widehat R_S(h)+\mathfrak R_m(H_k)+\frac\varepsilon2+\sqrt{\frac{\log k}{m}}\Big\}$$
--   is measurable, and its complement has probability at most $2e^{-m\varepsilon^2/2}$.
--
--   This is Eq. (4.5) in the proof of the SRM guarantee (Theorem 4.2), under the measurability conditions of `binary_uniform_deviation_measurable` instead of pointwise separability (compare `srm_all_classes_event_pointwise_separable`).
--
--   **Formalization Note.** The per-class Rademacher bound is applied at confidence $\delta_k=e^{-2m(\varepsilon/2+\sqrt{\log k/m})^2}\le e^{-m\varepsilon^2/2}/k^2$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67, Eq. (4.5)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Eq. (4.5) in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, p. 67) when the deviation suprema of every class are measurable:
with probability at least `1 - 2 exp(-m ε²/2)`, every `H_k` satisfies
`R(h) ≤ R̂_S(h) + R_m(H_k) + ε/2 + sqrt(log k / m)` simultaneously. -/
theorem srm_all_classes_event_measurable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hHk_dev : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' Hk k)))
    (hHk_ghost : ∀ k, 1 ≤ k → Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' Hk k)))
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))} ∧
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))}ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * ε ^ 2 / 2))) := by sorry

end FoundationsML.ModelSelection
