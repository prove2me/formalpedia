-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.reflect_interval_density_set
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:17.060671+00:00
-- url     : https://prove2.me/submissions/2d7c0829-f4b7-42af-98a0-1ed29e1f01a6

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
open Kyprianou.Ch08.StageB

theorem solution
    (W : ℝ → ℝ) (hW : Measurable W)
    (x a R : ℝ) (ha : R ≤ a) (B : Set ℝ) (hB : MeasurableSet B) :
    let A := (fun z : ℝ => a - z) ⁻¹' (B ∩ Icc (0 : ℝ) R)
    ((volume.restrict (Icc (0 : ℝ) a)).withDensity
      (fun z : ℝ => ENNReal.ofReal (killedIntervalDensity W a (a-x) z))) A =
        ∫⁻ y in B ∩ Icc (0 : ℝ) R,
          ENNReal.ofReal (killedIntervalDensity W a (a-x) (a-y)) := by
  dsimp only
  let F := fun y : ℝ => a - y
  let E := B ∩ Icc (0 : ℝ) R
  let A := F ⁻¹' E
  have hE : MeasurableSet E := hB.inter measurableSet_Icc
  have hF : Measurable F := measurable_const.sub measurable_id
  have hA : MeasurableSet A := hF hE
  have hSub : A ⊆ Icc (0 : ℝ) a := by
    intro z hz
    change a - z ∈ B ∩ Icc (0 : ℝ) R at hz
    exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
  let d := fun z : ℝ => ENNReal.ofReal (killedIntervalDensity W a (a-x) z)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp
    (((measurable_const.mul (hW.comp (measurable_const.sub measurable_id))).div_const _).sub
      (hW.comp (measurable_const.sub measurable_id)))
  have hPres : MeasurePreserving F volume volume := (volume : Measure ℝ).measurePreserving_sub_left a
  change ((volume.restrict (Icc (0 : ℝ) a)).withDensity d) A =
    ∫⁻ y in E, d (F y) ∂volume
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA, inter_eq_left.mpr hSub]
  have H := hPres.setLIntegral_comp_preimage hE (hd.comp hF)
  simpa only [A, F, Function.comp_apply, sub_sub_cancel] using H
