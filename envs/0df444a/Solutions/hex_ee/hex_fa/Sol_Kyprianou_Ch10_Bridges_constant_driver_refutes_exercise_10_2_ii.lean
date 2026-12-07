-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.constant_driver_refutes_exercise_10_2_ii
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:14:41.95671+00:00
-- url     : https://prove2.me/submissions/8253c825-e118-4cf8-b7c1-135de07b916a

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

private noncomputable def flat : Levy.PositiveJumpPaths ℝ where
  path _ w := w
  leftLimit _ w := w
  law := Measure.dirac
  probability _ := inferInstance
  coordinate_measurable _ := measurable_id
  initial _ := by simp
  left_limit_correct _ _ _ := tendsto_const_nhds
  no_negative_jump _ _ _ := le_rfl

private def zeroMechanism : Mechanism.Parameters where
  killing := 0
  drift := 0
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem zeroPsi (θ : Time) : Mechanism.psi zeroMechanism θ = 0 := by
  simp [Mechanism.psi, zeroMechanism]

private theorem flatLaw : Levy.HasLevyLaw flat := by
  refine ⟨fun _ _ => tendsto_const_nhds, ?_, ?_⟩
  · intro x s t
    have h : (fun w : ℝ => flat.path (s+t) w - flat.path s w) = fun _ => (0 : ℝ) := by
      funext w
      exact sub_self _
    rw [h]
    change (Measure.dirac x).map (fun _ : ℝ => (0 : ℝ)) =
      (Measure.dirac 0).map (fun w : ℝ => w)
    rw [Measure.map_dirac' measurable_const]
    change Measure.dirac (0 : ℝ) = (Measure.dirac (0 : ℝ)).map id
    rw [Measure.map_id]
  · intro x s t
    have h : (fun w : ℝ => flat.path (s+t) w - flat.path s w) = fun _ => (0 : ℝ) := by
      funext w
      exact sub_self _
    rw [h, MeasurableSpace.comap_const]
    letI : IsProbabilityMeasure (flat.law x) := flat.probability x
    exact indep_bot_right _

private theorem flatExponent :
    HasKilledLaplaceExponent flat (fun _ => (⊤ : Mass)) zeroMechanism := by
  intro x t θ
  simp [flat, zeroPsi, lintegral_dirac]

private theorem zeroSlope : HasRightSlope (Mechanism.psi zeroMechanism) (0 : EReal) := by
  simpa [HasRightSlope,zeroPsi] using
    (tendsto_const_nhds : Tendsto (fun _ : Time => (0 : EReal))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 0))

private theorem flatHistory (t : Time) :
    MeasurableSpace.comap (fun w : ℝ => fun _ : {r : Time // r ≤ t} => w) inferInstance =
      (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · exact (measurable_pi_lambda _ fun _ => measurable_id).comap_le
  · let r : {r : Time // r ≤ t} := ⟨0, zero_le⟩
    have h : Measurable (fun p : {r : Time // r ≤ t} → ℝ => p r) := measurable_pi_apply r
    have h' := h.comp (comap_measurable (fun w : ℝ => fun _ : {r : Time // r ≤ t} => w))
    have hh := h'.comap_le
    change MeasurableSpace.comap (id : ℝ → ℝ) _ ≤ _ at hh
    simpa only [MeasurableSpace.comap_id] using hh

private noncomputable def flatCandidate : Conditioning.CandidateLaw ℝ where
  original := Measure.dirac 1
  tilted := Measure.dirac 1
  original_probability := inferInstance
  filtration _ := inferInstance
  filtration_increases := monotone_const

private theorem flatConditioning : IsLevyConditioning flat 1 flatCandidate := by
  classical
  refine ⟨by simp [flatCandidate, flat], fun t => (flatHistory t).symm, ?_⟩
  intro t A _ hA
  change (Measure.dirac (1 : ℝ)) A = ∫⁻ w in A,
    (if (t : Mass) < Levy.firstStrictNegative flat.path w then ENNReal.ofReal (w / (1 : ℝ))
      else 0) ∂Measure.dirac (1 : ℝ)
  have hpass : Levy.firstStrictNegative flat.path (1 : ℝ) = ⊤ := by
    simp [Levy.firstStrictNegative, flat]
  rw [Measure.dirac_apply (1 : ℝ) A, setLIntegral_dirac _ A]
  by_cases ha : (1 : ℝ) ∈ A <;> simp [Set.indicator, ha, hpass]

theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certExercise10_2_ii := by
  intro h
  have hW : IsZeroScaleFunction zeroMechanism (fun _ => 0) := by
    refine ⟨fun _ => le_rfl, ?_⟩
    intro θ hθ
    rw [zeroPsi] at hθ
    exact (lt_irrefl _ hθ).elim
  have H := h ℝ (inferInstance : MeasurableSpace ℝ) flat zeroMechanism flatLaw flatExponent rfl
    ⟨0,zeroSlope,le_rfl⟩ 1 zero_lt_one flatCandidate _ flatConditioning hW univ MeasurableSet.univ
  have H₁ : (∫⁻ _t in Ici (0 : ℝ), (1 : Mass) ∂volume) = ⊤ := by
    simp [lintegral_const, Real.volume_Ici]
  simp only [flatCandidate,flat,Set.mem_univ,Set.setOf_true,measure_univ,
    univ_inter,ite_self,sub_zero,mul_zero,ENNReal.ofReal_zero,lintegral_zero] at H
  exact ENNReal.top_ne_zero (H₁.symm.trans H)
