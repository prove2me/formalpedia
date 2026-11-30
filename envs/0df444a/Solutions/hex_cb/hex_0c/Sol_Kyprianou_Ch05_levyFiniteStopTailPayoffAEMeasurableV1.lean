-- Prove2me | solution 1 for Kyprianou.Ch05.levyFiniteStopTailPayoffAEMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:48:08.819311+00:00
-- url     : https://prove2.me/submissions/bf425571-6bac-4dd4-8331-34e87da0fffc

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_31.hex_28.Thm_Kyprianou_Ch05_jointRationalDelayedHitApproxMeasurableV1
import Theorems.hex_e9.hex_04.Thm_Kyprianou_Ch05_discountedHitPayoffShiftV1
import Theorems.hex_60.hex_ee.Thm_Kyprianou_Ch05_levyStoppedTimeStateMeasurableV1
import Theorems.hex_f7.hex_c0.Thm_Kyprianou_Ch05_levyRationalPayoffAtStopV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The discounted tail payoff at a finite stop is almost surely measurable. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (hf : ∀ w, τ w ≠ ⊤) (x : ℝ)
    :
    AEMeasurable (fun w => ⨆ t : Ioi ((τ w).untopD 0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) P := by
  classical
  let s : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  let V : Ω → ℝ≥0 × ℝ := fun w => (s w, if τ w = ⊤ then 0 else X (s w) w)
  let Y : Ω → ℝ≥0 → ℝ := fun w u => X (s w + u) w - X (s w) w
  have hs (w : Ω) (hw : τ w ≠ ⊤) : τ w = (s w : WithTop ℝ≥0) := by
    cases h : τ w with
    | top => exact (hw h).elim
    | coe t =>
      change (t : WithTop ℝ≥0) = (((τ w).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
      rw [h]
      rfl
  have hV := Kyprianou.Ch05.levyStoppedTimeStateMeasurableV1 P F X hX hF τ hτ
  have hVm : Measurable V := hV.mono hτ.measurableSpace_le le_rfl
  have hY := (Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1 P F X hX hF
    (Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hX hF)
    τ hτ s hs).1
  have hB : {w | τ w ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hf
  rw [hB, Measure.restrict_univ] at hY
  let A : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
      if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |p.2 (Real.toNNReal q) - p.1| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : ℝ≥0∞) else ⊤
  let G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    if A p = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(A p).toReal))
  have hA : Measurable A := Kyprianou.Ch05.jointRationalDelayedHitApproxMeasurableV1
  have hG : Measurable G := Measurable.ite (hA (measurableSet_singleton ⊤)) measurable_const
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_neg.comp (ENNReal.measurable_toReal.comp hA))))
  have hD : Measurable (fun w => ENNReal.ofReal (Real.exp (-(s w : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (measurable_coe_nnreal_real.comp (hτ.measurable'.untopD 0))))
  have hGm : AEMeasurable (fun w => G (x - (V w).2, Y w)) P :=
    hG.comp_aemeasurable ((measurable_const.sub hVm.snd).aemeasurable.prodMk hY)
  apply (hD.aemeasurable.mul hGm).congr
  filter_upwards [Kyprianou.Ch05.levyRationalPayoffAtStopV1 P F X hX hF τ hτ x] with w hw
  have hw := hw (hf w)
  rw [Kyprianou.Ch05.discountedHitPayoffShiftV1 (fun t => X t w) (s w) x]
  have he : G (x - X (s w) w, Y w) =
      ⨆ u : Ioi (0 : ℝ≥0), if X (s w + (u : ℝ≥0)) w = x
        then ENNReal.ofReal (Real.exp (-((u : ℝ≥0) : ℝ))) else 0 := hw
  change ENNReal.ofReal (Real.exp (-(s w : ℝ))) * G (x - (V w).2, Y w) = _
  simp only [V, if_neg (hf w), he, sub_left_inj]
