-- Prove2me | solution 1 for KLP2012.Bridges.refractionValuePrimitiveProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:58:45.901236+00:00
-- url     : https://prove2.me/submissions/f2a47c72-9c56-430d-9ecf-6815f2d74426

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
import Theorems.hex_e4.hex_74.Thm_Noba2018_Periodic_Bridges_centeredConvolutionAsCausalPrimitive
open MeasureTheory Set Filter KLP2012 Noba2018.Periodic
open scoped NNReal Topology
noncomputable section

theorem solution (W V : ℝ → ℝ) (q δ r b : ℝ) (hb : 0<b)
    (hV0 : ∀ x<0,V x=0) (hVc : ContinuousOn V (Ici 0))
    (hWc : ContDiffOn ℝ 1 (deriv W) (Ioi 0))
    (hFit : deriv W b=hFunction V W q δ r b) (hH : hFunction V W q δ r b≠0) :
    let H := hFunction V W q δ r b
    ∀ x : ℝ, refractionValue V W q δ r b x =
      (1/H)*W x+(δ/H)*(∫ u in Ioo (0:ℝ) (x-b),deriv (deriv W) (b+u)*Wbar V (x-b-u)) := by
  intro H x
  by_cases hx : x≤b
  · have hh : Ioo (0:ℝ) (x-b)=∅ := Ioo_eq_empty (not_lt.mpr (sub_nonpos.mpr hx))
    rw [KLP2012.Bridges.valueBelowThreshold W V q δ r b x hV0 hx,hh]
    simp [H,div_eq_mul_inv,mul_comm]
  · have hp : 0<x-b := sub_pos.mpr (lt_of_not_ge hx)
    have e := Noba2018.Periodic.Bridges.centeredConvolutionAsCausalPrimitive (deriv W) V b hb hWc hVc (x-b) hp
    have hxb : b+(x-b)=x := by ring
    rw [hxb] at e
    unfold Noba2018.Periodic.convolution at e
    rw [if_neg hx] at e
    have E : (∫ y in (0:ℝ)..(x-b),V y*deriv W (x-y)) =
        ∫ y in b..x,V (x-y)*deriv W y := by
      let J (y : ℝ) := V (x-y)*deriv W y
      have hJ : (fun y=>V y*deriv W (x-y))=fun y=>J (x-y) := by
        funext y
        simp only [J,sub_sub_cancel]
      rw [hJ,intervalIntegral.integral_comp_sub_left,sub_zero,show x-(x-b)=b by ring]
    rw [←e,E,hFit]
    unfold refractionValue Wbar
    dsimp only [H]
    field_simp
    ring
