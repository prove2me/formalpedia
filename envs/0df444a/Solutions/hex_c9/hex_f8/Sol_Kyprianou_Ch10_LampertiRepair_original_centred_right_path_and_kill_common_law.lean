-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_centred_right_path_and_kill_common_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:21:17.617662+00:00
-- url     : https://prove2.me/submissions/371a132e-f484-40df-a7d5-e7a11bbd4db4

import Theorems.hex_72.hex_7c.Thm_Kyprianou_Ch10_LampertiRepair_extended_exponential_law_determined_by_strict_tails
import Theorems.hex_db.hex_90.Thm_Kyprianou_Ch10_LampertiRepair_original_centred_driver_full_law_is_independent_of_start
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (kill : Ω → Mass) (hk : Measurable kill)
    (hi : IndependentKilling X kill) (q : Time) (x y : ℝ)
    (hx : Killing.HasExponentialKilling (X.law x) kill q)
    (hy : Killing.HasExponentialKilling (X.law y) kill q) :
    let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let Z (w : Ω) : S := ⟨fun t => X.path 0 w - X.path t w,
      fun t => tendsto_const_nhds.sub (hX.1 w t)⟩
    (X.law x).map (fun w => (Z w,kill w)) =
      ((X.law y).map Z).prod ((X.law y).map kill) := by
  let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
  let Z (w : Ω) : S := ⟨fun t => X.path 0 w - X.path t w,
    fun t => tendsto_const_nhds.sub (hX.1 w t)⟩
  let Y := fun w t => X.path t w
  let N := MeasurableSpace.comap Y inferInstance
  letI : MeasurableSpace Ω := m
  have hn : N ≤ m := measurable_iff_comap_le.1 (measurable_pi_lambda _ X.coordinate_measurable)
  have hc (t : Time) : Measurable[N] (X.path t) := by
    exact Measurable.of_comap_le
      (MeasurableSpace.comap_le_comap_pi (g := fun r w => X.path r w) t)
  have hzN : Measurable[N] Z := by
    apply Measurable.subtype_mk
    exact @measurable_pi_lambda Ω Time (fun _ => ℝ) N _ _ (fun t => (hc 0).sub (hc t))
  have hz : Measurable Z := hzN.mono hn le_rfl
  have hC : (X.law x).map Z = (X.law y).map Z := by
    ext A hA
    obtain ⟨U,hU,rfl⟩ :=
      MeasurableSpace.measurableSet_comap.1 (show MeasurableSet[MeasurableSpace.comap (Subtype.val : S → Time → ℝ) inferInstance] A from hA)
    rw [Measure.map_apply hz (measurable_subtype_coe hU),Measure.map_apply hz (measurable_subtype_coe hU)]
    have hZv : Measurable (fun w t => X.path 0 w - X.path t w) :=
      measurable_pi_lambda _ (fun t => (X.coordinate_measurable 0).sub (X.coordinate_measurable t))
    have hh := congrArg (fun P : Measure (Time → ℝ) => P U) (Kyprianou.Ch10.LampertiRepair.original_centred_driver_full_law_is_independent_of_start X hX x y)
    change (X.law x) ((fun w t => X.path 0 w - X.path t w) ⁻¹' U) =
      (X.law y) ((fun w t => X.path 0 w - X.path t w) ⁻¹' U)
    simpa only [Measure.map_apply hZv hU] using hh
  have hInd : IndepFun Z kill (X.law x) :=
    indep_of_indep_of_le_left (hi x).symm (measurable_iff_comap_le.1 hzN)
  letI : IsProbabilityMeasure (X.law x) := X.probability x
  letI : IsProbabilityMeasure (X.law y) := X.probability y
  letI : IsProbabilityMeasure ((X.law x).map kill) := Measure.isProbabilityMeasure_map hk.aemeasurable
  letI : IsProbabilityMeasure ((X.law y).map kill) := Measure.isProbabilityMeasure_map hk.aemeasurable
  have hv (r : ℝ) (h : Killing.HasExponentialKilling (X.law r) kill q) :
      Killing.HasExponentialKilling ((X.law r).map kill) id q := by
    intro t
    rw [show {w : Mass | (t : Mass) < id w} = Ioi (t : Mass) from rfl,Measure.map_apply hk measurableSet_Ioi]
    exact h t
  change (X.law x).map (fun w => (Z w,kill w)) = ((X.law y).map Z).prod ((X.law y).map kill)
  rw [hInd.map_prod_eq_prod_map_map hz.aemeasurable hk.aemeasurable,hC,
    Kyprianou.Ch10.LampertiRepair.extended_exponential_law_determined_by_strict_tails ((X.law x).map kill) ((X.law y).map kill) q (hv x hx) (hv y hy)]
