-- Prove2me | Theorems.hex_41.hex_5c.Thm_Annulus_volume_holeF_le_pieceFam
-- name    : Annulus.volume_holeF_le_pieceFam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:55.33681+00:00
-- url     : https://prove2.me/theorems/415c90d9-d35e-5510-9ded-2f39b54d4450
-- title:
--   Annulus: volume hole F le piece Fam
-- statement:
--   The Annulus construction uses the volume hole F le piece Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L195-L205
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L195-L205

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

theorem Annulus.volume_holeF_le_pieceFam (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    volume (holeF P) ≤ volume (holeF (pieceFam P hw)) +
      ENNReal.ofReal (Fintype.card ι * (2 * w)) := by sorry
