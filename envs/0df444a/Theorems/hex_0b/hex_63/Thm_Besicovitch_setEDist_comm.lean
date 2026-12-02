-- Prove2me | Theorems.hex_0b.hex_63.Thm_Besicovitch_setEDist_comm
-- name    : Besicovitch.setEDist_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:15.920968+00:00
-- url     : https://prove2.me/theorems/0b6316b4-6f68-5d18-95e3-fe26b0df39e6
-- title:
--   Besicovitch: set EDist comm
-- statement:
--   Extended set distance is symmetric.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L33-L38
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L33-L38

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}

theorem Besicovitch.setEDist_comm (s t : Set X) : setEDist s t = setEDist t s := by sorry
