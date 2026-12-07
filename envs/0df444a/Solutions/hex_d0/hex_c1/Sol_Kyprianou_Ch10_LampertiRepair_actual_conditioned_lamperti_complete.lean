-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_conditioned_lamperti_complete
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:32:06.667941+00:00
-- url     : https://prove2.me/submissions/d7cd086b-0ef6-4517-b341-fab100c157a0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_14.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_generic_forward_lamperti_measurable
import Theorems.hex_c3.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_forward_inverse_cannot_pass_strict_negative
import Theorems.hex_18.hex_30.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_path_is_right_continuous
import Theorems.hex_fe.hex_dc.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_lamperti_two_way_from_original_comparison
import Theorems.hex_64.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_unkilled_forward_has_shared_mechanism_full_law
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast)
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X)
    (hK : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x)
    (CX : Conditioning.CandidateLaw Ω) (CY : Conditioning.CandidateLaw D)
    (hCX : IsLevyConditioning X x CX) (hCY : IsPopulationConditioning Y 0 x CY)
    (hQX : Conditioning.HasConditionedProbability CX)
    (hQY : Conditioning.HasConditionedProbability CY)
    (hYC : ∀ᵐ w ∂CY.tilted, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) :
    (CX.tilted.map (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
       CY.tilted.map (fun w : D => fun t : Time => Y.process t w)) ∧
    (CY.tilted.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
      CX.tilted.map (fun w : Ω => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w))) := by
  have hL := Kyprianou.Ch10.LampertiRepair.unkilled_forward_has_shared_mechanism_full_law X Y T hX hK hk hB hM hID x hx
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w t => hX.1 w t)
  have hF : Measurable (fun w : Ω => fun t : Time => lampertiForward X (fun _ => ⊤) w t) :=
    measurable_pi_lambda _ (Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable X.path X.coordinate_measurable (fun w t => hX.1 w t)
      (fun _ => ⊤) measurable_const)
  have hCR (w : Ω) (t : Time) :
      ContinuousWithinAt (lampertiForward X (fun _ => ⊤) w) (Ici t) t :=
    Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_is_right_continuous X w (fun _ => ⊤) (hX.1 w) (fun u => Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative (fun s => X.path s w) (hX.1 w) u) t
  exact Kyprianou.Ch10.LampertiRepair.conditioned_lamperti_two_way_from_original_comparison X hX Y x hx CX CY hCX hCY hQX hQY hJ hF hCR hYC hL
