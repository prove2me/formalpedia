-- Prove2me | Theorems.hex_20.hex_60.Thm_Annulus_ang_pieceFam
-- name    : Annulus.ang_pieceFam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:11.438791+00:00
-- url     : https://prove2.me/theorems/2060a44f-6f70-51fa-89e5-50b41d553256
-- title:
--   Annulus: ang piece Fam
-- statement:
--   The Annulus construction uses the ang piece Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L284-L285
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L284-L285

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

theorem Annulus.ang_pieceFam (P : ι → Plank) {w : ℝ} (hw : 0 < w) (p q : Σ i : ι, Fin (nPieces (P i) w)) :
    (pieceFam P hw p).ang (pieceFam P hw q) = (P p.1).ang (P q.1) := by sorry
