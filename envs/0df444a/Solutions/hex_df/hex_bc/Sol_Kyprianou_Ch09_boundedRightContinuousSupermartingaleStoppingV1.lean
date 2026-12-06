-- Prove2me | solution 1 for Kyprianou.Ch09.boundedRightContinuousSupermartingaleStoppingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:31:15.291423+00:00
-- url     : https://prove2.me/submissions/368338e4-a35c-4726-85b1-15c1fc49a06c

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_bc.hex_67.Thm_Kyprianou_Ch09_gridOptionalBoundV1
import Theorems.hex_b1.hex_47.Thm_Kyprianou_Ch09_nonnegativeLimitExpectationLeV1
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_3b.hex_a4.Thm_AvramDividend_Classical_dyadic_ceiling_index_sublevel_measurable

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Supermartingale Z F P)
    (hn : ∀ t w, 0 ≤ Z t w)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (T : ℝ≥0)
    (hT : ∀ w, τ w ≤ T) :
    Integrable (fun w => Z (τ w) w) P ∧
      (∫ w, Z (τ w) w ∂P) ≤ ∫ w, Z 0 w ∂P := by
  let t (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0)^n
  let ρ (n : ℕ) (w : Ω) : ℕ := Nat.ceil ((τ w : ℝ) * (2 : ℝ)^n)
  let R (n : ℕ) (w : Ω) : ℝ≥0 := t n (ρ n w)
  let f (n : ℕ) (w : Ω) : ℝ := Z (R n w) w
  have hDiscrete (n : ℕ) : Integrable (f n) P ∧
      (∫ w, f n w ∂P) ≤ ∫ w, Z 0 w ∂P := by
    apply Kyprianou.Ch09.gridOptionalBoundV1 P F Z hZ (t n) _ _
      (ρ n) (Nat.ceil ((T : ℝ) * (2 : ℝ)^n)) _
      (AvramDividend.Classical.dyadic_ceiling_index_sublevel_measurable F τ hτ n)
    · intro i j hij
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (show (0 : ℝ≥0) ≤ (2 : ℝ≥0)^n from zero_le)
    · simp [t]
    · intro w
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hT w)
        (pow_nonneg (by norm_num) _))
  have hLower (n : ℕ) (w : Ω) : τ w ≤ R n w := by
    have hp : (0 : ℝ) < (2 : ℝ)^n := pow_pos (by norm_num) _
    have hh := (le_div_iff₀ hp).mpr (Nat.le_ceil ((τ w : ℝ) * (2 : ℝ)^n))
    apply NNReal.coe_le_coe.mp
    simpa [R,t,ρ] using hh
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (Z (τ w) w)) := by
    filter_upwards [hr] with w hw
    have hR : Tendsto (fun n => R n w) atTop (𝓝 (τ w)) :=
      AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto (τ w)
    have hc : Tendsto (fun n => R n w) atTop (𝓝[Ici (τ w)] (τ w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hR,Eventually.of_forall (fun n => hLower n w)⟩
    exact (hw (τ w)).tendsto.comp hc
  exact Kyprianou.Ch09.nonnegativeLimitExpectationLeV1 P f _ _
    (integral_nonneg (hn 0)) (fun n => (hDiscrete n).1)
    (fun n => Eventually.of_forall (fun w => hn (R n w) w))
    (fun n => (hDiscrete n).2) hLim
