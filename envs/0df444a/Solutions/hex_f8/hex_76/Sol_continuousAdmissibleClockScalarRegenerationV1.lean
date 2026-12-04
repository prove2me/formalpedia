-- Prove2me | solution 1 for continuousAdmissibleClockScalarRegenerationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:20:25.337229+00:00
-- url     : https://prove2.me/submissions/b4205239-b792-44d7-8014-742b4c804e61

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

private theorem stoppingTimeMeasurableAtItsOwnStop
    {Ω : Type} (F : NNReal → MeasurableSpace Ω) (hF : Monotone F)
    (T : Ω → WithTop NNReal) (hT : IsStopTime F T) :
    @Measurable Ω (WithTop NNReal) (InformationAtStop F T) inferInstance T := by
  letI : MeasurableSpace Ω := InformationAtStop F T
  apply measurable_of_Iic
  intro q
  rcases eq_or_ne q ⊤ with hq | hq
  · simp [hq]
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hq
    subst q
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    have h : T ⁻¹' Iic (r : WithTop NNReal) ∩ {w | T w ≤ (t : WithTop NNReal)} =
        {w | T w ≤ ((min r t : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_setOf_eq,WithTop.coe_min,le_min_iff]
    rw [h]
    exact hF (min_le_right r t) _ (hT (min r t))

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    let τ (s : NNReal) (w : Ω) := inverseLocalTime L s w
    let R (s : NNReal) (w : Ω) := (τ s w).untopD 0
    ∀ s : NNReal, ∀ A : Set NNReal, MeasurableSet A →
      ∀ q : Nat → NNReal, ∀ B : Set (Nat → WithTop NNReal), MeasurableSet B →
      P {w | τ s w ≠ ⊤ ∧ R s w ∈ A ∧
        (fun n => if τ (s+q n) w = ⊤ then ⊤ else (↑(R (s+q n) w - R s w): WithTop NNReal)) ∈ B} =
        P {w | τ s w ≠ ⊤ ∧ R s w ∈ A} * P {w | (fun n => τ (q n) w) ∈ B} := by
  dsimp only
  intro s A hA q B hB
  obtain ⟨T,hT,hAE,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegenerationWithoutCompleteness P F X L
      hX hL hCont s
  let D : Set Ω := {w | (T w).untopD 0 ∈ A}
  have hTs := stoppingTimeMeasurableAtItsOwnStop F hL.1.1 T hT
  have hD : @MeasurableSet Ω (InformationAtStop F T) D :=
    ((WithTop.measurable_untopD 0).comp hTs) hA
  have he1 : ∀ᵐ w ∂P, w ∈ D ↔ (inverseLocalTime L s w).untopD 0 ∈ A := by
    filter_upwards [hAE] with w hw
    simp [D,hw]
  have hMeasure1 : P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧ (inverseLocalTime L s w).untopD 0 ∈ A} := by
    apply measure_congr
    filter_upwards [he1] with w hw
    apply propext
    change (_ ∧ w ∈ D) ↔ (_ ∧ (inverseLocalTime L s w).untopD 0 ∈ A)
    rw [hw]
  rw [← hMeasure1, ← hReg D hD q B hB]
  apply measure_congr
  filter_upwards [he1] with w hw
  apply propext
  change (_ ∧ (inverseLocalTime L s w).untopD 0 ∈ A ∧ _) ↔ (_ ∧ w ∈ D ∧ _)
  rw [hw]
