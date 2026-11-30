-- Prove2me | Theorems.hex_2e.hex_ed.Thm_Annulus_holeF_subset_pieceFam
-- name    : Annulus.holeF_subset_pieceFam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:54.120309+00:00
-- url     : https://prove2.me/theorems/2eed453f-bc1b-5419-8df3-00c6ac1beb44
-- title:
--   Annulus: hole F subset piece Fam
-- statement:
--   The Annulus construction uses the hole F subset piece Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L185-L193
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L185-L193

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.holeF_subset_pieceFam (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    holeF P ⊆ holeF (pieceFam P hw) ∪ ⋃ i, ((enlarged (P i) w \ (P i).carrier) ∩ unitDisk) := by sorry
