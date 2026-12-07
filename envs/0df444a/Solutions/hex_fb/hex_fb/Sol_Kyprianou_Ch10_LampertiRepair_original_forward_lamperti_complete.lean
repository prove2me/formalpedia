-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_forward_lamperti_complete
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:59:41.987002+00:00
-- url     : https://prove2.me/submissions/20d600c7-20e1-435b-aa65-215fb947915c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7d.hex_23.Thm_Kyprianou_Ch10_LampertiRepair_branching_mechanism_negative_part_linear_growth
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_14.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_generic_forward_lamperti_measurable
import Theorems.hex_23.hex_91.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_mass_path_jointly_measurable
import Theorems.hex_c3.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_forward_inverse_cannot_pass_strict_negative
import Theorems.hex_18.hex_30.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_path_is_right_continuous
import Theorems.hex_85.hex_db.Thm_Kyprianou_Ch10_LampertiRepair_identified_mechanism_gives_branching
import Theorems.hex_c1.hex_8a.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_identified_mechanism
import Theorems.hex_b6.hex_ec.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_has_cadlag_population
import Theorems.hex_25.hex_f4.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_has_markov_population
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
      (kill : Ω → Mass) (T : Mechanism.Parameters), Measurable kill →
        StageDPathwise.theorem10_2_forward_pathwise X kill T := by
  intro Ω m X kill T hM
  intro hX hI hK hExp
  obtain ⟨Y,hMark,hLaw,hRead,hZero⟩ := Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_markov_population X T kill hX hM hI hK hExp
  have hRight (w : Ω) (t : Time) :
      ContinuousWithinAt (lampertiForward X kill w) (Ici t) t :=
    Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_is_right_continuous X w kill (hX.1 w) (fun t => Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative (fun s => X.path s w) (hX.1 w) t) t
  have hJ : Measurable (fun z : Time × Ω => lampertiForward X kill z.2 z.1) :=
    Kyprianou.Ch10.LampertiRepair.right_continuous_mass_path_jointly_measurable (fun t w => lampertiForward X kill w t)
      (Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable X.path X.coordinate_measurable (fun w t => hX.1 w t) kill hM) hRight
  have hLawM := Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_identified_mechanism X hX T kill hM hI hK ((Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal) (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
    (Kyprianou.Ch10.LampertiRepair.branching_mechanism_negative_part_linear_growth T) hJ hRight hExp Y hLaw hRead hZero
  have hCad := Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_cadlag_population X hX T kill hM hI hK hExp Y hLaw hRead hZero
  exact ⟨Y,Kyprianou.Ch10.LampertiRepair.identified_mechanism_gives_branching Y T hLawM,hMark,hCad,hLawM,fun x _ => hLaw x,hRead⟩
