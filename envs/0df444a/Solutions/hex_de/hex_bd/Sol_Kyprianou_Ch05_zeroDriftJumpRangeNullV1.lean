-- Prove2me | solution 1 for Kyprianou.Ch05.zeroDriftJumpRangeNullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:23:34.445654+00:00
-- url     : https://prove2.me/submissions/cd83d6c5-b19e-46ee-b619-580e969c8c1a

import Mathlib
import Theorems.hex_bf.hex_be.Thm_Kyprianou_Ch05_pureJumpPrefixOnHorizonV1
import Theorems.hex_3c.hex_6e.Thm_Kyprianou_Ch05_absoluteJumpPrefixIncrementBoundV1
import Theorems.hex_5a.hex_08.Thm_Kyprianou_Ch05_nonnegativePrefixClockCompactNullV1
import Theorems.hex_c8.hex_27.Thm_Kyprianou_Ch05_pureJumpClockFactorV1
import Theorems.hex_6f.hex_15.Thm_Kyprianou_Ch05_pureJumpCompactNullImageV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Transfer the compact null variation-clock range to the signed jump path. -/
theorem solution
    (f : ℝ≥0 → ℝ)
    (hf : ∀ t : ℝ≥0,
      Summable (fun s : Ioc (0 : ℝ≥0) t => |f s - leftLim f s|) ∧
      f t = ∑' s : Ioc (0 : ℝ≥0) t, (f s - leftLim f s)) :
    ∀ T : ℝ≥0, volume (closure (f '' Icc 0 T)) = 0 := by
  intro T
  classical
  obtain ⟨j, hj, hp⟩ := Kyprianou.Ch05.pureJumpPrefixOnHorizonV1 f T hf
  let V (t : ℝ≥0) := ∑' s, if s ≤ t then |j s| else 0
  obtain ⟨K, hc, hn, hK⟩ := Kyprianou.Ch05.nonnegativePrefixClockCompactNullV1
    (fun s => |j s|) (fun s => abs_nonneg _) hj
  have hVK (t : ℝ≥0) : V t ∈ K := by
    simpa [V, Set.indicator] using hK t
  have hpair (u : ℝ≥0) (hu : u ∈ Icc 0 T)
      (v : ℝ≥0) (hv : v ∈ Icc 0 T) :
      |f u - f v| ≤ |V u - V v| := by
    rcases le_total u v with huv | hvu
    · calc
        |f u - f v| = |f v - f u| := abs_sub_comm _ _
        _ ≤ V v - V u := by
          rw [hp v hv, hp u hu]
          exact Kyprianou.Ch05.absoluteJumpPrefixIncrementBoundV1 j hj u v huv
        _ ≤ |V u - V v| := by
          rw [abs_sub_comm]
          exact le_abs_self _
    · calc
        |f u - f v| ≤ V u - V v := by
          rw [hp u hu, hp v hv]
          exact Kyprianou.Ch05.absoluteJumpPrefixIncrementBoundV1 j hj v u hvu
        _ ≤ |V u - V v| := le_abs_self _
  obtain ⟨g, hg, hval⟩ := Kyprianou.Ch05.pureJumpClockFactorV1 f V T hpair
  apply Kyprianou.Ch05.pureJumpCompactNullImageV1 f T K g hc hn hg
  rintro x ⟨t, ht, rfl⟩
  exact ⟨V t, hVK t, hval t ht⟩

