-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.conditioned_lamperti_two_way_from_original_comparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:22:59.555901+00:00
-- url     : https://prove2.me/submissions/f502adc0-4b1d-4ec3-bd53-fedc388b69f4

import Theorems.hex_9e.hex_86.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_measurable
import Theorems.hex_7a.hex_30.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_reverse_law_by_clock_inversion
import Theorems.hex_22.hex_70.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_reciprocal_clock_finite_on_compact_windows
import Theorems.hex_01.hex_7c.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_reciprocal_moment_bound
import Theorems.hex_3a.hex_7d.Thm_Kyprianou_Ch10_Bridges_conditioned_levy_never_strict_negative
import Theorems.hex_b9.hex_a5.Thm_Kyprianou_Ch10_Bridges_all_reciprocal_inverse_finite_of_integer_times
import Theorems.hex_76.hex_67.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_finite_of_unit_stopped_weight
import Theorems.hex_b0.hex_0d.Thm_Kyprianou_Ch10_Bridges_forward_mass_weight_from_marginal_law
import Theorems.hex_19.hex_49.Thm_Kyprianou_Ch10_Bridges_conditioned_lamperti_forward_law_from_original
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast)
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (Y : CSBPRaw D)
    (x : Time) (hx : 0 < x)
    (CX : Conditioning.CandidateLaw Ω) (CY : Conditioning.CandidateLaw D)
    (hCX : IsLevyConditioning X x CX) (hCY : IsPopulationConditioning Y 0 x CY)
    (hQX : Conditioning.HasConditionedProbability CX)
    (hQY : Conditioning.HasConditionedProbability CY)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hM : Measurable (fun w : Ω => fun t : Time => lampertiForward X (fun _ => ⊤) w t))
    (hR : ∀ w t, ContinuousWithinAt (lampertiForward X (fun _ => ⊤) w) (Ici t) t)
    (hYC : ∀ᵐ w ∂CY.tilted, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hLaw : (X.law (x : ℝ)).map (fun w : Ω => fun t : Time => lampertiForward X (fun _ => ⊤) w t) =
       (Y.law x).map (fun w : D => fun t : Time => Y.process t w)) :
    (CX.tilted.map (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
       CY.tilted.map (fun w : D => fun t : Time => Y.process t w)) ∧
    (CY.tilted.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
      CX.tilted.map (fun w : Ω => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w))) := by
  letI : IsProbabilityMeasure CX.tilted := ⟨hQX⟩
  have hD (r : Time) (E : Set Ω) (hr : 0 < r) (hE : MeasurableSet[levyNaturalPast X r] E) :
      CX.tilted E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ) :=
    hCX.2.2 r E hr (by rw [hCX.2.1 r]; exact hE)
  have hForward := Kyprianou.Ch10.Bridges.conditioned_lamperti_forward_law_from_original X hX Y x CX.tilted hD CY hCY hQY hM hLaw
  refine ⟨hForward,?_⟩
  have hInitial (t : Time) :
      (X.law (x : ℝ)).map (fun w => lampertiForward X (fun _ => ⊤) w t) =
        (Y.law x).map (Y.process t) := by
    have H := congrArg (Measure.map (fun z : Time → Mass => z t)) hLaw
    rw [Measure.map_map (measurable_pi_apply t) hM,
      Measure.map_map (measurable_pi_apply t) (measurable_pi_lambda _ Y.measurable_coordinate)] at H
    exact H
  have hMass (t : Time) (ht : 0 < t) :
      (∫⁻ w, ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
        ∂X.law (x : ℝ)) = 1 :=
    Kyprianou.Ch10.Bridges.forward_mass_weight_from_marginal_law X Y x t ht CY hCY hQY ((measurable_pi_apply t).comp hM).aemeasurable (hInitial t)
  have hσ := Kyprianou.Ch10.Bridges.all_reciprocal_inverse_finite_of_integer_times CX.tilted (Clock.reciprocal X.path) (fun n =>
    Kyprianou.Ch10.Bridges.reciprocal_inverse_finite_of_unit_stopped_weight X hX x ((n : Time)+1) CX.tilted hD (hMass _ (by positivity)))
  have hNon := Kyprianou.Ch10.Bridges.conditioned_levy_never_strict_negative X hX x CX.tilted hD
  have hBudget := Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_clock_finite_on_compact_windows X.path CX.tilted hJ (ENNReal.ofReal ((x : ℝ)⁻¹))
    ENNReal.ofReal_ne_top (fun t ht => Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_moment_bound X hX x t hx ht CX hCX)
  have hLive : ∀ᵐ w ∂CX.tilted, Levy.firstStrictNegative X.path w = ⊤ ∧
      (∀ t : Time, Clock.reciprocal X.path w t ≠ ⊤) ∧
      ∀ t : Time, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≠ ⊤ :=
    hNon.and (hBudget.and hσ)
  have hXP (w : Ω) : Measurable (fun t => X.path t w) :=
    hJ.comp (measurable_id.prodMk measurable_const)
  have hRaw : Measurable (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) :=
    measurable_pi_lambda _ (fun t => ENNReal.measurable_ofReal.comp
      (hJ.comp ((ENNReal.measurable_toNNReal.comp (Kyprianou.Ch10.Bridges.reciprocal_inverse_measurable X hX (t : Mass))).prodMk measurable_id)))
  exact Kyprianou.Ch10.LampertiRepair.conditioned_reverse_law_by_clock_inversion X Y CX.tilted CY.tilted hXP hR hRaw hLive hYC hForward
