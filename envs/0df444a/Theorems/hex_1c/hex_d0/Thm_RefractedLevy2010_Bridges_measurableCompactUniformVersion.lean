-- Prove2me | Theorems.hex_1c.hex_d0.Thm_RefractedLevy2010_Bridges_measurableCompactUniformVersion
-- name    : RefractedLevy2010.Bridges.measurableCompactUniformVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:18:44.070567+00:00
-- url     : https://prove2.me/theorems/1cd0f4b9-e0a2-59c4-bf22-82275968fdb3
-- title:
--   The same compact-uniform limit has measurable sections
-- statement:
--   The same compact-uniform limit has measurable sections.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

/-- Choose one jointly consistent collection of time sections, without making a separate
null-set choice for each time. -/

theorem RefractedLevy2010.Bridges.measurableCompactUniformVersion {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℕ → T → Ω → ℝ) (S : T → Set T)
    (hm : ∀ n t, Measurable (M n t))
    (h : ∀ᵐ ω ∂P, ∃ g : T → ℝ,
      (∀ t, Tendsto (fun n => M n t ω) atTop (𝓝 (g t))) ∧
      ∀ t, TendstoUniformlyOn (fun n x => M n x ω) g atTop (S t)) :
    ∃ G : T → Ω → ℝ, (∀ t, Measurable (G t)) ∧
      ∀ᵐ ω ∂P, ∀ t, TendstoUniformlyOn (fun n x => M n x ω) (fun x => G x ω) atTop (S t)  := by sorry
