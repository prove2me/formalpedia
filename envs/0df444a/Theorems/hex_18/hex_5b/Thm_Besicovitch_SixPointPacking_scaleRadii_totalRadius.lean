-- Prove2me | Theorems.hex_18.hex_5b.Thm_Besicovitch_SixPointPacking_scaleRadii_totalRadius
-- name    : Besicovitch.SixPointPacking.scaleRadii_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:07.393516+00:00
-- url     : https://prove2.me/theorems/185b5854-91cb-5323-8c66-c24e3fd3e4f3
-- title:
--   Six Point Packing: scale Radii total Radius
-- statement:
--   The Six Point Packing construction uses the scale Radii total Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L56-L59
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean#L56-L59

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.scaleRadii_totalRadius (packing : SixPointPacking configuration) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (packing.scaleRadii q hq0 hq1).totalRadius = q * packing.totalRadius := by sorry
