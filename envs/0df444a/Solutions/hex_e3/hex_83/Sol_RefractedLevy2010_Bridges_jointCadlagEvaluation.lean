-- Prove2me | solution 1 for RefractedLevy2010.Bridges.jointCadlagEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:09:52.162839+00:00
-- url     : https://prove2.me/submissions/c88ded82-4614-4e61-872e-74cec68dcbc3

import Mathlib
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal Topology
noncomputable section

theorem solution :
    ∃ E : ℝ≥0 × (ℝ≥0 → ℝ) → ℝ, Measurable E ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (t,f) = f t := by
  let F (n : ℕ) (k : ℕ × (ℝ≥0 → ℝ)) : ℝ :=
    k.2 ((k.1 : ℝ≥0) / (2 : ℝ≥0)^n)
  have hF (n : ℕ) : Measurable (F n) := by
    apply measurable_from_prod_countable_right
    intro k
    change Measurable (fun f : ℝ≥0 → ℝ => f ((k : ℝ≥0) / (2 : ℝ≥0)^n))
    exact measurable_pi_apply _
  let C (n : ℕ) (z : ℝ≥0 × (ℝ≥0 → ℝ)) : ℕ :=
    Nat.ceil ((z.1 : ℝ)*(2 : ℝ)^n)
  have hC (n : ℕ) : Measurable (C n) := by
    exact ((NNReal.continuous_coe.measurable.comp measurable_fst).mul_const ((2 : ℝ)^n)).nat_ceil
  let D (n : ℕ) (z : ℝ≥0 × (ℝ≥0 → ℝ)) : EReal := (F n (C n z,z.2) : ℝ)
  have hD (n : ℕ) : Measurable (D n) :=
    measurable_coe_real_ereal.comp ((hF n).comp ((hC n).prodMk measurable_snd))
  let E (z : ℝ≥0 × (ℝ≥0 → ℝ)) : ℝ := (limsup (fun n => D n z) atTop).toReal
  refine ⟨E,measurable_ereal_toReal.comp (Measurable.limsup hD),?_⟩
  intro f hf t
  have ht : Tendsto
      (fun n : ℕ => (Nat.ceil ((t : ℝ)*(2 : ℝ)^n) : ℝ≥0) / (2 : ℝ≥0)^n)
      atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨dyadic_ceiling_nnreal_tendsto t,
      Eventually.of_forall fun n => mem_Ici.mpr (dyadic_ceiling_time_ge_nnreal t n)⟩
  have hL : Tendsto (fun n => D n (t,f)) atTop (𝓝 ((f t : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp ((hf t).tendsto.comp ht)
  change (limsup (fun n => D n (t,f)) atTop).toReal = f t
  rw [hL.limsup_eq,EReal.toReal_coe]
