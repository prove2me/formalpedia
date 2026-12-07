-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_alive_raw_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:18:48.070467+00:00
-- url     : https://prove2.me/submissions/c2dbf27d-a07d-4f8c-84d7-c44cd2a64993

import Theorems.hex_9c.hex_71.Thm_Kyprianou_Ch10_LampertiRepair_actual_positive_forward_restart_uses_decoder
import Theorems.hex_bf.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_stopped_state_measurable
import Theorems.hex_c9.hex_fc.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_raw_prefix_at_inverse
import Theorems.hex_69.hex_60.Thm_Kyprianou_Ch10_Bridges_levy_clamped_clock_evaluation_measurable
import Theorems.hex_d1.hex_b8.Thm_Kyprianou_Ch10_LampertiRepair_strict_negative_is_stopping_in_original_right_history
import Theorems.hex_b6.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_original_reciprocal_inverse_is_stopping_time
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (kill : Ω → Mass) (s : Time) :
    let θ (a : Time) (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
    let z (a : Time) (w : Ω) := if θ a w = ⊤ then 0 else X.path (θ a w).toNNReal w
    let H := fun w => (z s w, fun b : {a : Time // a ≤ s} => ENNReal.ofReal (z b.1 w))
    let B := {w | θ s w < Levy.firstStrictNegative X.path w ∧ 0 < z s w}
    let A := {w | lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤}
    (∃ hθ : IsStoppingTime F.rightCont (θ s),
      MeasurableSet[hθ.measurableSpace] B ∧ Measurable[hθ.measurableSpace] H) ∧
    A = (B ∩ {w | θ s w ≠ ⊤}) ∩ {w | ((θ s w).toNNReal : Mass) < kill w} ∧
    (∀ w ∈ A, ENNReal.ofReal (H w).1 = lampertiForward X kill w s ∧
      ∀ b : {a : Time // a ≤ s}, (H w).2 b = lampertiForward X kill w b.1) := by
  let θ (a : Time) (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
  let z (a : Time) (w : Ω) := if θ a w = ⊤ then 0 else X.path (θ a w).toNNReal w
  let H := fun w => (z s w, fun b : {a : Time // a ≤ s} => ENNReal.ofReal (z b.1 w))
  let B := {w | θ s w < Levy.firstStrictNegative X.path w ∧ 0 < z s w}
  let A := {w | lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤}
  have hStop (a : Time) : IsStoppingTime F.rightCont (θ a) :=
    Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_is_stopping_time X hX (a : Mass) F (fun r => (hF r).ge)
  have hc (r t : Time) (h : r ≤ t) : Measurable[F t] (X.path r) := by
    rw [hF]
    exact (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.2 r t h
  have hNeg : IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) :=
    Kyprianou.Ch10.LampertiRepair.strict_negative_is_stopping_in_original_right_history X hX F hc
  have hCap (a r : Time) : Measurable[F.rightCont r] (fun w =>
      X.path (min (θ a w) (r : Mass)).toNNReal w) :=
    (Kyprianou.Ch10.Bridges.levy_clamped_clock_evaluation_measurable X hX (a : Mass) r).mono ((hF r).ge.trans ((F.le_rightCont) r)) le_rfl
  have hPrefix := Kyprianou.Ch10.LampertiRepair.actual_forward_raw_prefix_at_inverse X F.rightCont hStop hCap kill s
  have hz : Measurable[(hStop s).measurableSpace] (z s) :=
    measurable_snd.comp (Kyprianou.Ch10.LampertiRepair.actual_finite_stopped_state_measurable (θ s) (hStop s) X.path 0 (hCap s))
  have hBefore : MeasurableSet[(hStop s).measurableSpace]
      {w | θ s w < Levy.firstStrictNegative X.path w} := by
    have H' := (hNeg.measurableSet_stopping_time_le (hStop s)).compl
    have H'' : {w | θ s w < Levy.firstStrictNegative X.path w} =
        {w | Levy.firstStrictNegative X.path w ≤ θ s w}ᶜ := by
      ext w
      change θ s w < Levy.firstStrictNegative X.path w ↔
        ¬ Levy.firstStrictNegative X.path w ≤ θ s w
      exact not_le.symm
    rw [H'']
    exact H' 
  have hB : MeasurableSet[(hStop s).measurableSpace] B := hBefore.inter (hz measurableSet_Ioi)
  have hh : Measurable[(hStop s).measurableSpace] H := hz.prodMk hPrefix.1
  have hj : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w r => hX.1 w r)
  have hJ (w : Ω) : Measurable (fun r : Time => X.path r w) :=
    hj.comp (measurable_id.prodMk measurable_const)
  have hAlive (w : Ω) :
      w ∈ A ↔ θ s w ≠ ⊤ ∧ θ s w < Levy.firstStrictNegative X.path w ∧
        0 < X.path (θ s w).toNNReal w ∧ θ s w < kill w :=
    (Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder X hX kill w s (hJ w)).1
  refine ⟨⟨hStop s,hB,hh⟩,?_,?_⟩
  · ext w
    rw [hAlive w]
    change _ ↔ ((θ s w < Levy.firstStrictNegative X.path w ∧ 0 < z s w) ∧ θ s w ≠ ⊤) ∧
      ((θ s w).toNNReal : Mass) < kill w
    by_cases hw : θ s w = ⊤
    · simp [hw]
    · simp only [hw,not_false_eq_true,true_and,and_true,z,if_false,ENNReal.coe_toNNReal hw]
      tauto
  · intro w hw
    obtain ⟨hf,hn,hp,hk⟩ := (hAlive w).1 hw
    refine ⟨?_,hPrefix.2 w hf hk hn⟩
    change ENNReal.ofReal (z s w) = lampertiForward X kill w s
    rw [show z s w = X.path (θ s w).toNNReal w by simp [z,hf]]
    exact ((Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder X hX kill w s (hJ w)).2 hw).1.symm
