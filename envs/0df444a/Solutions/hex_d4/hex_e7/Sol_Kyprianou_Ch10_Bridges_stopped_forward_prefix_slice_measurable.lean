-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.stopped_forward_prefix_slice_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:19:04.383472+00:00
-- url     : https://prove2.me/submissions/038f5e07-3613-42ea-89e4-e47cb8bcf3ec

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_25.hex_05.Thm_Kyprianou_Ch10_Bridges_closed_clock_cutoff_measurable_in_later_history
import Theorems.hex_69.hex_60.Thm_Kyprianou_Ch10_Bridges_levy_clamped_clock_evaluation_measurable
import Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (t b r : Time) (hbr : b < r)
    (B : Set ({s : Time // s ≤ t} → Mass)) (hB : MeasurableSet B) :
    MeasurableSet[levyNaturalPast X r]
      ({w | Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≤ (b : Mass)} ∩
        {w | (fun s : {s : Time // s ≤ t} =>
          ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w)
            (s.1 : Mass)).toNNReal w)) ∈ B}) := by
  let σ := fun (u : Time) w => Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
  let E := {w | σ t w ≤ (b : Mass)}
  let G (w : Ω) (s : {s : Time // s ≤ t}) :=
    ENNReal.ofReal (X.path (min (σ s.1 w) (r : Mass)).toNNReal w)
  let H (w : Ω) (s : {s : Time // s ≤ t}) :=
    ENNReal.ofReal (X.path (σ s.1 w).toNNReal w)
  have hE : MeasurableSet[levyNaturalPast X r] E :=
    closed_clock_cutoff_measurable_in_later_history (levyNaturalPast X)
      (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).1 (σ t)
      (reciprocal_inverse_before_natural_past X hX (t : Mass)) b r hbr
  have hG : @Measurable Ω ({s : Time // s ≤ t} → Mass) (levyNaturalPast X r) inferInstance G := by
    have hCoord (s : {q : Time // q ≤ t}) :
        @Measurable Ω Mass (levyNaturalPast X r) inferInstance (fun w => G w s) :=
      ENNReal.measurable_ofReal.comp (levy_clamped_clock_evaluation_measurable X hX (s.1 : Mass) r)
    letI : MeasurableSpace Ω := levyNaturalPast X r
    exact measurable_pi_lambda G hCoord
  have hEq : E ∩ H ⁻¹' B = E ∩ G ⁻¹' B := by
    ext w
    by_cases hw : w ∈ E
    · have hh : H w = G w := by
        funext s
        have hes : σ s.1 w ≤ σ t w := sInf_le_sInf
          (fun _ h => ⟨h.1, (ENNReal.coe_le_coe.mpr s.2).trans_lt h.2⟩)
        have hsr : σ s.1 w ≤ (r : Mass) :=
          hes.trans ((show σ t w ≤ (b : Mass) from hw).trans (ENNReal.coe_le_coe.mpr hbr.le))
        simp [H,G,min_eq_left hsr]
      simp only [mem_inter_iff, mem_preimage, hw, true_and, hh]
    · simp [hw]
  change MeasurableSet[levyNaturalPast X r] (E ∩ H ⁻¹' B)
  rw [hEq]
  exact hE.inter (hG hB)
