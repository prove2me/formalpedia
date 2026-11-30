-- Prove2me | Theorems.hex_19.hex_17.Thm_Kyprianou_Ch06_Bridges_separatedLevyPathClockProductLawV2
-- name    : Kyprianou.Ch06.Bridges.separatedLevyPathClockProductLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:26:12.65021+00:00
-- url     : https://prove2.me/theorems/19178fcf-ac8e-5fd1-8d56-294f9bf8e077
-- title:
--   Separated Lévy history, gap increment, future path and clock product law
-- statement:
--   A raw-history observable at a is independent of the fresh shifted path. Evaluating that path at b-a gives the gap increment. The pair of history observable and gap is measurable in the raw history at b and independent of the fresh path at b. The independent exponential clock has the exponential real law and is independent of the triple. These facts yield the displayed product law.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.separatedLevyPathClockProductLawV2 {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (a b : NNReal) (hab : a ≤ b)
    (H : (NNReal → Real) → Real) (hH : Measurable H)
    (hRaw : Measurable[PerfCorrMSQ.natFiltr X a] (fun w => H (fun u => X u w)))
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let U := fun w => H (fun u => X u w)
    let V := fun w => X b w-X a w
    let W := fun w u => X (b+u) w-X b w
    P.map (fun w => (((U w,V w),W w),(e w : Real))) =
      (((P.map U).prod (P.map (X (b-a)))).prod (P.map (fun w u => X u w))).prod
        (expMeasure p) := by
  sorry
