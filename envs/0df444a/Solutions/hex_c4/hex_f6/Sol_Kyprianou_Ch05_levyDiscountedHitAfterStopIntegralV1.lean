-- Prove2me | solution 1 for Kyprianou.Ch05.levyDiscountedHitAfterStopIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:58:22.739676+00:00
-- url     : https://prove2.me/submissions/36e09212-90a1-4d4d-8d54-c18861bd708b

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_31.hex_28.Thm_Kyprianou_Ch05_jointRationalDelayedHitApproxMeasurableV1
import Theorems.hex_27.hex_37.Thm_Kyprianou_Ch05_stoppedStateFutureDiscountedIntegralV1
import Theorems.hex_e9.hex_04.Thm_Kyprianou_Ch05_discountedHitPayoffShiftV1
import Theorems.hex_60.hex_ee.Thm_Kyprianou_Ch05_levyStoppedTimeStateMeasurableV1
import Theorems.hex_fe.hex_76.Thm_Kyprianou_Ch05_levyStoppedStateFutureProductV1
import Theorems.hex_f7.hex_c0.Thm_Kyprianou_Ch05_levyRationalPayoffAtStopV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Strong Markov factorisation for discounted strictly-future hitting
payoffs, including extended stopping times by restriction to finite stops. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (x : ℝ) :
    let μ := P.restrict {w | τ w ≠ ⊤}
    let s := fun w => (τ w).untopD 0
    let H := fun z : ℝ => ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P
    (∫⁻ w, ⨆ t : Ioi (s w),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂μ) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(s w : ℝ))) * H (x - X (s w) w) ∂μ := by
  classical
  let B : Set Ω := {w | τ w ≠ ⊤}
  let μ := P.restrict B
  let s : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  let V : Ω → ℝ≥0 × ℝ := fun w => (s w, if τ w = ⊤ then 0 else X (s w) w)
  let Y : Ω → ℝ≥0 → ℝ := fun w u => X (s w + u) w - X (s w) w
  let ν := P.map (fun w u => X u w)
  let D : ℝ≥0 × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-(p.1 : ℝ)))
  let A : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
      if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |p.2 (Real.toNNReal q) - p.1| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : ℝ≥0∞) else ⊤
  let G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    if A p = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(A p).toReal))
  let g : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p => G (x - p.1.2, p.2)
  let H : ℝ → ℝ≥0∞ := fun z => ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
    if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P
  have hB : MeasurableSet B := hτ.measurableSet_eq_top.compl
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
  have hLaw := Kyprianou.Ch05.levyStoppedStateFutureProductV1 P F X hX hF τ hτ s hs V hV
  have hXmeas := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hXmeas
  have hA : Measurable A := Kyprianou.Ch05.jointRationalDelayedHitApproxMeasurableV1
  have hG : Measurable G := by
    exact Measurable.ite (hA (measurableSet_singleton ⊤)) measurable_const
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_neg.comp (ENNReal.measurable_toReal.comp hA))))
  have hg : Measurable g := hG.comp
    ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hD : Measurable D := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_neg.comp (measurable_coe_nnreal_real.comp measurable_fst)))
  have hBase (z : ℝ) : (∫⁻ y, G (z, y) ∂ν) = H z := by
    have heq : (∫⁻ y, G (z, y) ∂ν) =
        ∫⁻ w, G (z, fun u => X u w) ∂P :=
      lintegral_map' (hG.comp (measurable_prodMk_left (x := z))).aemeasurable hXmeas
    rw [heq]
    apply lintegral_congr_ae
    have h0 := Kyprianou.Ch05.levyRationalPayoffAtStopV1 P F X hX hF
      (fun _ => (0 : WithTop ℝ≥0)) (isStoppingTime_const F (0 : ℝ≥0)) z
    filter_upwards [h0] with w hw
    have he := hw (by exact WithTop.coe_ne_top)
    simpa [G, A, hX.start_zero] using he
  change (∫⁻ w, ⨆ t : Ioi (s w), if X t w = x
    then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂μ) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(s w : ℝ))) * H (x - X (s w) w) ∂μ
  calc
    _ = ∫⁻ w, D (V w) * g (V w, Y w) ∂μ := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' hB).2
      filter_upwards [Kyprianou.Ch05.levyRationalPayoffAtStopV1 P F X hX hF τ hτ x] with w hw hf
      rw [Kyprianou.Ch05.discountedHitPayoffShiftV1 (fun t => X t w) (s w) x]
      have he : G (x - X (s w) w, Y w) =
          ⨆ u : Ioi (0 : ℝ≥0), if X (s w + (u : ℝ≥0)) w = x
            then ENNReal.ofReal (Real.exp (-((u : ℝ≥0) : ℝ))) else 0 := hw hf
      simp only [D, V, g, if_neg hf, he, sub_left_inj]
    _ = ∫⁻ w, D (V w) * (∫⁻ y, g (V w, y) ∂ν) ∂μ :=
      Kyprianou.Ch05.stoppedStateFutureDiscountedIntegralV1 μ ν V Y hVm.aemeasurable hY hLaw D hD g hg
    _ = _ := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' hB).2
      filter_upwards [] with w hf
      simp only [D, V, g, if_neg hf, hBase]
