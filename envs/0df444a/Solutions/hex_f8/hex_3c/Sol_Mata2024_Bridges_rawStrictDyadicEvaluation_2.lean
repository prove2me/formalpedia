-- Prove2me | solution 2 for Mata2024.Bridges.rawStrictDyadicEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:06:26.19352+00:00
-- url     : https://prove2.me/submissions/a99590bc-c163-4b9a-a67c-d955712ee197

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (A : ℝ≥0→U→ℝ) (hmA : ∀ t, Measurable (A t)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    Measurable (fun z : ℝ≥0×U => limUnder atTop (fun n => A (d n (C n z.1)) z.2)) := by
  intro d C
  refine (StronglyMeasurable.limUnder (f := fun n (z : ℝ≥0×U) => A (d n (C n z.1)) z.2)
    (fun n => ?_)).measurable
  apply Measurable.stronglyMeasurable
  have e : (fun z : ℝ≥0×U => A (d n (C n z.1)) z.2) =
      (fun p : U × ℕ => A (d n p.2) p.1) ∘ (fun z => (z.2, C n z.1)) := rfl
  rw [e]
  have h1 : Measurable (fun p : U × ℕ => A (d n p.2) p.1) :=
    measurable_from_prod_countable_left (fun k => by simpa using hmA (d n k))
  have h3 : Measurable (fun z : ℝ≥0×U => C n z.1) :=
    (Nat.measurable_ceil.comp (measurable_fst.coe_nnreal_real.mul_const _)).add_const 1
  exact h1.comp (measurable_snd.prodMk h3)
