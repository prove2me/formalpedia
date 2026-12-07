-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.stopped_forward_prefix_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:48:14.44185+00:00
-- url     : https://prove2.me/submissions/ce248185-a9d4-4945-97b7-66100abc6c8e

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.WithDensity
import Theorems.hex_9e.hex_86.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_measurable
import Theorems.hex_5c.hex_f0.Thm_Kyprianou_Ch10_Bridges_levy_global_joint_measurability
import Theorems.hex_e8.hex_af.Thm_Kyprianou_Ch10_Bridges_stopped_levy_density_as_forward_mass
import Theorems.hex_0e.hex_57.Thm_Kyprianou_Ch10_Bridges_map_law_from_exhausted_stopped_density
import Theorems.hex_98.hex_d6.Thm_Kyprianou_Ch10_Bridges_stopped_forward_prefix_density_bound

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (hMass : (∫⁻ w, ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
        ∂X.law (x : ℝ)) = 1) :
    let P := X.law (x : ℝ)
    let D := fun w => ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
    let G := fun w (s : {s : Time // s ≤ t}) =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w)
            (s.1 : Mass)).toNNReal w)
    (P.withDensity D).map G = Q.map G := by
  intro P D G
  let σ := fun w => Clock.inverse (Clock.reciprocal X.path w) (t : Mass)
  let S := fun n : ℕ => {w | σ w ≤ ((n : Time) : Mass)}
  have hmσ : Measurable σ := reciprocal_inverse_measurable X hX _
  have hSm (n : ℕ) : MeasurableSet (S n) := hmσ measurableSet_Iic
  have hSo : Monotone S := fun a b hab _ hw =>
    (show _ ≤ ((a : Time) : Mass) from hw).trans (by exact_mod_cast hab)
  have hS : (⋃ n, S n) = {w | σ w ≠ ⊤} := by
    ext w
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (show σ w ≤ ((n : Time) : Mass) from hn)
    · intro hw
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (show σ w ≠ ⊤ from hw)
      exact mem_iUnion.mpr ⟨n, show σ w ≤ ((n : Time) : Mass) by
        simpa only [ENNReal.coe_natCast] using hn.le⟩
  have hJ := levy_global_joint_measurability X hX
  have hG : Measurable G := measurable_pi_lambda _ (fun s =>
    ENNReal.measurable_ofReal.comp
      (hJ.comp ((ENNReal.measurable_toNNReal.comp (reciprocal_inverse_measurable X hX (s.1 : Mass))).prodMk measurable_id)))
  have hZero : ∀ᵐ w ∂P.restrict (⋃ n, S n)ᶜ, D w = 0 := by
    filter_upwards [ae_restrict_mem (μ := P) (MeasurableSet.iUnion hSm).compl] with w hw
    have he : σ w = ⊤ := by
      by_contra hn
      apply hw
      rwa [hS]
    change ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ)) = 0
    rw [← stopped_levy_density_as_forward_mass X x t w]
    change (if σ w = ⊤ then 0 else levyDensity X x (σ w).toNNReal w) = 0
    rw [if_pos he]
  apply map_law_from_exhausted_stopped_density P Q D hMass G hG S hSm hSo hZero
  intro n B hB
  rw [inter_comm (G ⁻¹' B) (S n)]
  have hBnd := stopped_forward_prefix_density_bound X hX x Q t n hD B hB
  change (∫⁻ w in S n ∩ G ⁻¹' B, levyDensity X x (σ w).toNNReal w ∂P) ≤ Q (S n ∩ G ⁻¹' B) at hBnd
  convert hBnd using 1
  apply setLIntegral_congr_fun ((hSm n).inter (hG hB))
  intro w hw
  have hn := ne_top_of_le_ne_top ENNReal.coe_ne_top (show σ w ≤ ((n : Time) : Mass) from hw.1)
  change ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ)) = _
  rw [← stopped_levy_density_as_forward_mass X x t w]
  change (if σ w = ⊤ then 0 else levyDensity X x (σ w).toNNReal w) = _
  rw [if_neg hn]
