-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_markov_all_states_at_positive_start
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:52:59.498173+00:00
-- url     : https://prove2.me/submissions/0233ee64-6523-4bb9-bada-b81e29067cbf

import Theorems.hex_f2.hex_e4.Thm_Kyprianou_Ch10_LampertiRepair_positive_markov_law_extends_across_absorbing_endpoints
import Theorems.hex_14.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_positive_markov_kernel
import Theorems.hex_c3.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_forward_inverse_cannot_pass_strict_negative
import Theorems.hex_79.hex_98.Thm_Kyprianou_Ch10_LampertiRepair_forward_absorbing_endpoints_from_clock_geometry
import Theorems.hex_a7.hex_5b.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_interior_positive_at_reciprocal_clock
import Theorems.hex_14.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_generic_forward_lamperti_measurable
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : Time) (hx : 0 < x) (s t : Time)
    (A : Set Ω) (B : Set Mass) (hB : MeasurableSet B)
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun w (r : {a : Time // a ≤ s}) => lampertiForward X kill w r.1) inferInstance] A) :
    let Y := fun t w => lampertiForward X kill w t
    let K (z : Mass) := if z = ⊤ then Measure.dirac (⊤ : Mass)
      else if z = 0 then Measure.dirac (0 : Mass)
      else (X.law (z.toNNReal : ℝ)).map (Y t)
    (X.law (x : ℝ)) (A ∩ {w | Y (s+t) w ∈ B}) =
      ∫⁻ w in A, K (Y s w) B ∂X.law (x : ℝ) := by
  let Y := fun t w => lampertiForward X kill w t
  let K (z : Mass) := if z = ⊤ then Measure.dirac (⊤ : Mass)
    else if z = 0 then Measure.dirac (0 : Mass)
    else (X.law (z.toNNReal : ℝ)).map (Y t)
  let P := X.law (x : ℝ)
  have hYm (r : Time) : Measurable (Y r) := Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable X.path X.coordinate_measurable
    (fun w t => hX.1 w t) kill hM r
  have hInt := Kyprianou.Ch10.LampertiRepair.actual_forward_interior_positive_at_reciprocal_clock X T kill F hF hX hM hI hK (x : ℝ)
    (NNReal.coe_pos.mpr hx) (hE x hx) (s : Mass)
  have hAbs : ∀ᵐ w ∂P, (Y s w = 0 → Y (s+t) w = 0) ∧ (Y s w = ⊤ → Y (s+t) w = ⊤) := by
    filter_upwards [hInt] with w hw
    have H := Kyprianou.Ch10.LampertiRepair.forward_absorbing_endpoints_from_clock_geometry X kill w s t
    have hb (a : Time) : Clock.inverse (Clock.reciprocal X.path w) (a : Mass) ≤
        Levy.firstStrictNegative X.path w :=
      (by
        have h := Kyprianou.Ch10.LampertiRepair.forward_inverse_cannot_pass_strict_negative (fun r => X.path r w) (fun r => hX.1 w r) a
        exact h)
    exact ⟨(H hb hw).2,(H hb hw).1⟩
  have hPos := Kyprianou.Ch10.LampertiRepair.actual_forward_positive_markov_kernel X T kill F hF hX hM hI hE hK x hx s t A B hB hA
  have hm : MeasurableSet (A ∩ {w | Y s w ∈ Ioo (0 : Mass) ⊤}) := by
    have hb : Measurable (fun w (r : {a : Time // a ≤ s}) => Y r.1 w) :=
      measurable_pi_lambda _ fun r => hYm r.1
    exact (measurable_iff_comap_le.1 hb _ hA).inter ((hYm s) measurableSet_Ioo)
  have hKP (w : Ω) (hw : Y s w ∈ Ioo (0 : Mass) ⊤) :
      K (Y s w) B = ((X.law ((Y s w).toNNReal : ℝ)).map (Y t)) B := by
    simp [K,hw.1.ne.symm,hw.2.ne]
  have hPos' : P ((A ∩ {w | Y s w ∈ Ioo (0 : Mass) ⊤}) ∩ (Y (s+t)) ⁻¹' B) =
      ∫⁻ w in A ∩ {w | Y s w ∈ Ioo (0 : Mass) ⊤}, K (Y s w) B ∂P := by
    refine hPos.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem hm] with w hw
    exact (hKP w hw.2).symm
  have hK0 : K 0 B = B.indicator (fun _ => 1) 0 := by
    simp only [K,ENNReal.zero_ne_top,if_false,if_true]
    exact Measure.dirac_apply' _ hB
  have hKtop : K ⊤ B = B.indicator (fun _ => 1) ⊤ := by
    simp only [K,if_pos rfl]
    exact Measure.dirac_apply' _ hB
  exact Kyprianou.Ch10.LampertiRepair.positive_markov_law_extends_across_absorbing_endpoints P (Y s) (Y (s+t)) (hYm s) (hYm (s+t)) A B hB
    (fun z => K z B) hAbs hK0 hKtop hPos'
