-- Prove2me | solution 1 for Mata2024.Bridges.rawStrictDyadicEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:41.64169+00:00
-- url     : https://prove2.me/submissions/44c8f62f-9aaa-4352-ae56-7554ff26676c

import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (A : ℝ≥0→U→ℝ) (hmA : ∀ t, Measurable (A t)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    Measurable (fun z : ℝ≥0×U => limUnder atTop (fun n => A (d n (C n z.1)) z.2)) := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  have H (n : ℕ) : Measurable (fun z : ℝ≥0×U => A (d n (C n z.1)) z.2) := by
    have hc : Measurable (C n) := (Mata2024.Bridges.strictDyadicApproximants).1 n
    have hQ : Measurable (fun z : ℕ×U => A (d n z.1) z.2) :=
      measurable_from_prod_countable_right (fun k => hmA (d n k))
    exact hQ.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  exact (StronglyMeasurable.limUnder (l:=atTop) (fun n => (H n).stronglyMeasurable)).measurable
