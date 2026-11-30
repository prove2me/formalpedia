-- Prove2me | solution 1 for Kyprianou.Ch06.canonicalExcursionConfigurationAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:03:18.902399+00:00
-- url     : https://prove2.me/submissions/b192227d-dd9b-4628-94c0-487baa3501ed

import Theorems.hex_d1.hex_11.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeAEMeasurableV2
import Theorems.hex_b2.hex_e3.Thm_Kyprianou_Ch06_canonicalTerminalExcursionAEMeasurableV2
import Theorems.hex_38.hex_08.Thm_Kyprianou_Ch06_canonicalPreterminalConfigurationAEMeasurableV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Measurability of the actual excursion configuration. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    AEMeasurable (fun omega => (totalLocalTimeV2 L omega,
      terminalExcursionV2 X L omega, preterminalExcursionConfigurationV2 X L omega)) P := by
  have hm : ∀ n : Nat, AEMeasurable (L n) P := by
    intro n
    exact ((hLocal.2.2.1 n).mono (hLocal.1.2 n) le_rfl).aemeasurable
  have hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w) := by
    filter_upwards [hLocal.2.2.2.1] with w hw
    exact hw.2.1
  have hl := Bridges.totalLocalTimeAEMeasurableV2 P L hm hmono
  have ht := canonicalTerminalExcursionAEMeasurableV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  have hc := canonicalPreterminalConfigurationAEMeasurableV2 P X F L hX hLocal hComplete hAdapted hIndependentOfPast
  exact hl.prodMk (ht.prodMk hc)
