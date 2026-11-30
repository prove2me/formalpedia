-- Prove2me | solution 1 for ExoticMean.Periodization.mean_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:40.634321+00:00
-- url     : https://prove2.me/submissions/7e9fef7a-bf39-4e62-9c67-e8a7c14ccab5

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_c1.hex_b2.Thm_ExoticMean_Periodization_periodize_smul
public import Theorems.hex_90.hex_dc.Thm_ExoticMean_Periodization_mean_le
public import Theorems.hex_6e.hex_6e.Thm_ExoticMean_Periodization_mean_interval

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (h1 : m one = 1) (hT : ∀ a f, m (translate a f) = m f)
    (f : TestFunction) (a b C : ℝ) (hab : a ≤ b) (_hC : 0 ≤ C)
    (hf : ∀ᵐ r ∂volume, ‖f.val r‖ ≤ (Ioc a b).indicator (fun _ => C) r) :
    ‖m (periodize f)‖ ≤ (b - a) * C := by
  have scaling (c : ℝ) : m (periodize (interval a b c)) = c * (b - a) := by
    have heq := periodize_smul (interval a b c) (interval a b 1) c
      (Eventually.of_forall (fun r => by
        change (Ioc a b).indicator (fun _ => c) r =
          c * (Ioc a b).indicator (fun _ => (1 : ℝ)) r
        by_cases hr : r ∈ Ioc a b <;> simp [hr]))
    rw [heq, map_smul, mean_interval m hpos h1 hT a b hab]
    rfl
  have hlo : m (periodize (interval a b (-C))) ≤ m (periodize f) := by
    apply mean_le m hpos
    filter_upwards [hf] with r hr
    change (Ioc a b).indicator (fun _ => -C) r ≤ f.val r
    rw [Real.norm_eq_abs] at hr
    by_cases hm : r ∈ Ioc a b
    · simpa [hm] using (abs_le.mp hr).1
    · simp only [indicator_of_notMem hm] at *
      simpa using (abs_le.mp hr).1
  have hhi : m (periodize f) ≤ m (periodize (interval a b C)) := by
    apply mean_le m hpos
    filter_upwards [hf] with r hr
    exact (le_abs_self _).trans hr
  rw [scaling] at hlo hhi
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith
end ExoticMean.Periodization
