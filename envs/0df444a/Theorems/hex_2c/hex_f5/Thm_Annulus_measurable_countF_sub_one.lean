-- Prove2me | Theorems.hex_2c.hex_f5.Thm_Annulus_measurable_countF_sub_one
-- name    : Annulus.measurable_countF_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:48.240651+00:00
-- url     : https://prove2.me/theorems/2cf581c5-702c-5e1f-8705-515862eec203
-- title:
--   Annulus: measurable count F sub one
-- statement:
--   The Annulus construction uses the measurable count F sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L43-L45
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L43-L45

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.measurable_countF_sub_one (P : ι → Plank) :
    Measurable fun x => (countF P x : ℝ≥0∞) - 1 := by sorry
