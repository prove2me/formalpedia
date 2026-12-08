-- Prove2me | Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
-- name    : Noba2018.Periodic.deriv_positive_compact_average
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:33:29.990573+00:00
-- url     : https://prove2.me/theorems/18ef9022-e29e-562c-86e8-9d4623d52a74
-- title:
--   deriv positive compact average
-- statement:
--   Commute the first derivative with a finite probability average over compact positive shifts.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- A positive translation of a compactly supported probability sees only
the continuous part of the test; no regularity is asked outside (0,∞). -/
private theorem integrable_shifted_of_positive_compact_support
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) :
    Integrable (fun s => f (x+s)) μ := by
  let g := (Ioi (0 : ℝ)).piecewise f (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  have he : (fun s => f (x+s)) =ᵐ[μ] (fun s => g (x+s)) := by
    filter_upwards [hμ] with s hs
    have H : 0 < x+s := hx.trans_le (add_le_add_right hs.1 x)
    simp [g,H]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (show Icc (x+a) (x+b) ⊆ Ioi (0 : ℝ) from fun s hs => hx.trans_le hs.1))
  apply Integrable.of_bound ((hg.comp (measurable_const.add measurable_id)).aestronglyMeasurable.congr he.symm) C
  filter_upwards [hμ] with s hs
  exact hC _ ⟨add_le_add_right hs.1 x,add_le_add_right hs.2 x⟩

/-- Derivative commutes with the compact probability average as long as all
shifted points stay strictly positive. Works with C¹ only and can be iterated
in the C² case. -/

theorem Noba2018.Periodic.deriv_positive_compact_average (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    deriv (fun y => ∫ s, f (y+s) ∂μ) x = ∫ s, deriv f (x+s) ∂μ := by sorry
