-- Prove2me | Theorems.hex_3d.hex_b1.Thm_Besicovitch_ForcesOneRectifiability_mono
-- name    : Besicovitch.ForcesOneRectifiability.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:40.102933+00:00
-- url     : https://prove2.me/theorems/3db1a69f-3862-5243-8cbd-93c904b5c8b8
-- title:
--   Forces One Rectifiability: mono
-- statement:
--   Forcing is monotone in the threshold: a larger density hypothesis is a stronger one.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L28-L31
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean#L28-L31

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c2.hex_ad.Def_Besicovitch_Sigma_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.ForcesOneRectifiability.mono {β β' : ℝ≥0∞} (h : β ≤ β')
    (hβ : ForcesOneRectifiability X β) : ForcesOneRectifiability X β' := by sorry
