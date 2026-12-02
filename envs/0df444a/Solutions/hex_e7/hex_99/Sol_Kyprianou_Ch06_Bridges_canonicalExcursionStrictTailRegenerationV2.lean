-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T07:08:40.211626+00:00
-- url     : https://prove2.me/submissions/0c16d61e-fdc1-422b-aa31-d85b75f39c76
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_7b.hex_c2.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionTailMarginalV2
import Theorems.hex_95.hex_38.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionPriorTailCondIndepV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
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
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let prior (s : NNReal) (w : Omega) :=
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else ((life w).untopD 0-s : NNReal),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1-s,a.2)))
    ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet A → MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
          P {w | actual w ∈ B} := by
  intro life term config actual prior tail s A B hA hB
  let S : Set Omega := {w | (s : WithTop NNReal) < totalLocalTimeV2 L w}
  let C (w : Omega) := preterminalExcursionConfigurationV2 X L w
  let T (w : Omega) :
      WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    (if totalLocalTimeV2 L w = ⊤ then ⊤ else
        (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal),
      terminalExcursionV2 X L w,
      ((C w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
        (fun a => (a.1 - s, a.2)))
  let U : Set Omega :=
    {w | w ∈ S ∧ (C w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A}
  let V : Set Omega := {w | w ∈ S ∧ T w ∈ B}
  let J : Set Omega :=
    {w | w ∈ S ∧ (C w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A
      ∧ T w ∈ B}
  let W : Set Omega :=
    {w | (totalLocalTimeV2 L w, terminalExcursionV2 X L w, C w) ∈ B}
  change P J = P U * P W
  have hTail : P V = P S * P W :=
    Kyprianou.Ch06.Bridges.canonicalExcursionTailMarginalV2
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast s B hB
  have hCI : P J * P S = P U * P V :=
    Kyprianou.Ch06.Bridges.canonicalExcursionPriorTailCondIndepV2
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast s A B hA hB
  by_cases hz : P S = 0
  · have hJ : P J = 0 := le_antisymm
      (hz ▸ measure_mono (show J ⊆ S from fun _ hw => hw.1)) zero_le
    have hU : P U = 0 := le_antisymm
      (hz ▸ measure_mono (show U ⊆ S from fun _ hw => hw.1)) zero_le
    rw [hJ, hU, zero_mul]
  · have hSfin : P S ≠ ⊤ := by
      have hle := measure_mono (Set.subset_univ S) (μ := P)
      rw [measure_univ] at hle
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    have hm : P J * P S = (P U * P W) * P S := by
      rw [hCI, hTail, mul_comm (P S) (P W), ← mul_assoc]
    exact (ENNReal.mul_left_inj hz hSfin).mp hm
