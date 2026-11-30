-- Prove2me | Theorems.hex_01.hex_31.Thm_FoundationsML_ModelSelection_srm_oracle_comparison_measurable
-- name    : FoundationsML.ModelSelection.srm_oracle_comparison_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:59:20.295817+00:00
-- url     : https://prove2.me/theorems/013196f0-6db9-4631-a872-6d1add700241
-- title:
--   SRM guarantee, oracle-comparison form (Theorem 4.2, measurable suprema)
-- statement:
--   The SRM learning guarantee in oracle-comparison form, under measurability of the deviation suprema.
--
--   The setting is that of `srm_learning_guarantee_measurable`. $(H_k)_{k\ge1}$ is a nested family of sets of measurable $\{-1,+1\}$-valued hypotheses, $c$ is a measurable target, $m\ge1$, $k(h)$ is the least index with $h\in H_k$, and $h_S^{SRM}$ minimizes $\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$ over all $k\ge1$ and $h\in H_k$. For every $k$, the maps $S\mapsto\sup_{h\in H_k}(R(h)-\widehat R_S(h))$ and $(S,S')\mapsto\sup_{h\in H_k}(\widehat R_{S'}(h)-\widehat R_S(h))$ are measurable. Fix any comparator $h^*\in\bigcup_{k\ge1}H_k$ and $\delta\in(0,1)$. Then with probability at least $1-\delta$,
--   $$R(h_S^{SRM})\le R(h^*)+2\,\mathfrak R_m(H_{k(h^*)})+\sqrt{\frac{\log k(h^*)}{m}}+\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--
--   This is the reading of Theorem 4.2 given in the text. SRM competes with an oracle that knows the class $H_{k(h^*)}$ containing a good hypothesis, at the extra cost $\sqrt{\log k(h^*)/m}$.
--
--   **Formalization Note.** The two measurability hypotheses (`hHk_dev`, `hHk_ghost`) are those of `srm_learning_guarantee_measurable`, which this statement specializes to a fixed comparator.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2 and the discussion following it, pp. 66-67

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Oracle-comparison form of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, p. 66) when the deviation suprema of every `H_k` are measurable:
for any fixed comparator `h*` in the union, with probability `≥ 1 - δ`,
`R(h_SRM) ≤ R(h*) + 2 R_m(H_{k(h*)}) + sqrt(log k(h*) / m) + sqrt(2 log(3/δ) / m)`. -/
theorem srm_oracle_comparison_measurable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hHk_dev : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' Hk k)))
    (hHk_ghost : ∀ k, 1 ≤ k → Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' Hk k)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hstar : X → ℝ) (hstar_mem : hstar ∈ ⋃ k ≥ 1, Hk k)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        GeneralizationError D c hstar + 2 * RademacherComplexity D (Hk (LeastIndex Hk hstar)) m +
          Real.sqrt (Real.log (LeastIndex Hk hstar) / m) +
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal := by sorry

end FoundationsML.ModelSelection
