-- Prove2me | solution 1 for actualBivariateLadderKernelMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:53:44.099303+00:00
-- url     : https://prove2.me/submissions/cb42c8f1-24e8-4bca-8460-8850e5ec7e5d

import Mathlib
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w)) :
    ∃ (I : ℝ × Omega → WithTop NNReal) (H : ℝ × Omega → ℝ × ℝ)
      (K : ℝ → Measure (ℝ × ℝ)),
      Measurable I ∧ Measurable H ∧ Measurable K ∧
      (∀ᵐ w ∂P, ∀ r : ℝ,
        I (r,w) = inverseLocalTime L r.toNNReal w ∧
        H (r,w) =
          ((((inverseLocalTime L r.toNNReal w).untopD 0 : NNReal) : ℝ),
            runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w)) ∧
      (∀ r, K r = Measure.map (fun w => H (r,w))
        (P.restrict {w | I (r,w) ≠ ⊤})) ∧
      ∀ (r : ℝ) (B : Set (ℝ × ℝ)), MeasurableSet B →
      K r B = P {w | let t := inverseLocalTime L r.toNNReal w
        t ≠ ⊤ ∧ (((t.untopD 0 : NNReal) : ℝ),runningMaximum X (t.untopD 0) w) ∈ B} := by
  classical
  obtain ⟨J,hJ,hJval⟩ := Kyprianou.Ch06.WorkerC.measurableInverseJoint L hLm
  obtain ⟨hM,hMrc⟩ := Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous P
    (fun _ => m) X hX ⟨fun _ _ _ => le_rfl,fun _ => le_rfl⟩
    (fun _ _ h => measurableSet_of_null h) hX.1
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let I (z : ℝ × Omega) := J (z.1.toNNReal,z.2)
  let V (z : ℝ × Omega) := (I z).untopD 0
  let H (z : ℝ × Omega) : ℝ × ℝ := ((V z : ℝ),E ((fun u => runningMaximum X u z.2),V z))
  have hI : Measurable I := hJ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hV : Measurable V := (WithTop.measurable_untopD 0).comp hI
  have hMax : Measurable (fun w t => runningMaximum X t w) := measurable_pi_lambda _ hM
  have hH : Measurable H :=
    (NNReal.continuous_coe.measurable.comp hV).prodMk
      (hE.comp ((hMax.comp measurable_snd).prodMk hV))
  let K (r : ℝ) := Measure.map (fun w => H (r,w)) (P.restrict {w | I (r,w) ≠ ⊤})
  have hIeq : ∀ᵐ w ∂P, ∀ r : ℝ, I (r,w) = inverseLocalTime L r.toNNReal w :=
    hMono.mono (fun w hw r => hJval w hw r.toNNReal)
  have hAE : ∀ᵐ w ∂P, ∀ r : ℝ, I (r,w) = inverseLocalTime L r.toNNReal w ∧
      H (r,w) = ((((inverseLocalTime L r.toNNReal w).untopD 0 : NNReal) : ℝ),
        runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w) := by
    filter_upwards [hIeq,hMrc] with w hw hrc r
    exact ⟨hw r,by simp only [H,V,hw r,hEval _ hrc]⟩
  have hS : MeasurableSet {z : ℝ × Omega | I z ≠ ⊤} := (hI (measurableSet_singleton ⊤)).compl
  have hKB (r : ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
      K r B = P {w | I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B} := by
    have hp : Measurable (fun w : Omega => (r,w)) := measurable_const.prodMk measurable_id
    have hHr : Measurable (fun w : Omega => H (r,w)) := hH.comp hp
    rw [show K r = Measure.map (fun w => H (r,w)) (P.restrict {w | I (r,w) ≠ ⊤}) from rfl,
      Measure.map_apply hHr hB,
      Measure.restrict_apply (hHr hB)]
    congr 1
    ext w
    exact and_comm
  have hKm : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    let E' : Set (ℝ × Omega) := {z | I z ≠ ⊤ ∧ H z ∈ B}
    have hEm : MeasurableSet E' := hS.inter (hH hB)
    let f : ℝ × Omega → ENNReal := E'.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hEm
    have hp (r : ℝ) : Measurable (fun w : Omega => (r,w)) := measurable_const.prodMk measurable_id
    have heq : (fun r => K r B) = fun r => ∫⁻ w, f (r,w) ∂P := by
      funext r
      rw [hKB r B hB]
      have he : (fun w => f (r,w)) = ({w | I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B} : Set Omega).indicator (fun _ => 1) := by
        funext w
        rfl
      have hEr : MeasurableSet {w | I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B} := (hp r) hEm
      rw [he]
      exact (lintegral_indicator_one (μ := P) hEr).symm
    rw [heq]
    apply Measurable.lintegral_prod_right
    change Measurable f
    exact hf
  refine ⟨I,H,K,hI,hH,hKm,hAE,fun _ => rfl,?_⟩
  intro r B hB
  rw [hKB r B hB]
  apply measure_congr
  filter_upwards [hAE] with w hw
  obtain ⟨hIr,hHr⟩ := hw r
  change (I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B) =
    (inverseLocalTime L r.toNNReal w ≠ ⊤ ∧
      ((((inverseLocalTime L r.toNNReal w).untopD 0 : NNReal) : ℝ),
        runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w) ∈ B)
  rw [hIr,hHr]
