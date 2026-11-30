-- Prove2me | Theorems.hex_11.hex_ac.Thm_Kyprianou_Ch06_Bridges_finiteClockAttainmentFromRegenerationV2
-- name    : Kyprianou.Ch06.Bridges.finiteClockAttainmentFromRegenerationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:30:13.947785+00:00
-- url     : https://prove2.me/theorems/11ac1eee-c052-5951-b449-cae2d3d8f961
-- title:
--   Finite clock attainment from regeneration at arbitrarily late times
-- statement:
--   Under the displayed fixed positive probability of an increment after late regeneration times, a finite total monotone clock necessarily attains its terminal level almost surely.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A nondecreasing clock reaches every finite terminal level if successive
late regeneration times have a fixed positive probability of a further
positive increment. Boundedness of the pre-regeneration clock is a stopped
event, which permits the fixed-probability argument on a finite ceiling. -/
theorem Kyprianou.Ch06.Bridges.finiteClockAttainmentFromRegenerationV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal) (T : Nat → Omega → WithTop NNReal)
    (q : ENNReal) (hq : q ≠ 0) (u delta : NNReal) (hd : 0 < delta)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (hLate : ∀ᵐ w ∂P, ∀ n : Nat, T n w ≠ ⊤ →
      (n : NNReal) ≤ (T n w).untopD 0)
    (hNoCeiling : ∀ᵐ w ∂P, (¬ ∃ t : NNReal, ∀ s, L s w ≤ L t w) →
      ∀ n, T n w ≠ ⊤)
    (hMeas : ∀ K n : Nat, NullMeasurableSet
      {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K ∧
        delta ≤ L ((T n w).untopD 0 + u) w - L ((T n w).untopD 0) w} P)
    (hRegen : ∀ K n : Nat,
      P {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K ∧
        delta ≤ L ((T n w).untopD 0 + u) w - L ((T n w).untopD 0) w} =
      q * P {w | T n w ≠ ⊤ ∧ L ((T n w).untopD 0) w ≤ K}) :
    ∀ᵐ w ∂P, totalLocalTimeV2 L w ≠ ⊤ →
      ∃ t : NNReal, ∀ s, L s w ≤ L t w := by
  sorry
