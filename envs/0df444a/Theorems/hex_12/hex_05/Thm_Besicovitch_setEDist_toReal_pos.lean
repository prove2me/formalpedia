-- Prove2me | Theorems.hex_12.hex_05.Thm_Besicovitch_setEDist_toReal_pos
-- name    : Besicovitch.setEDist_toReal_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:17.87344+00:00
-- url     : https://prove2.me/theorems/12059beb-12ad-577e-b5ee-32589b3a256c
-- title:
--   Besicovitch: set EDist to Real pos
-- statement:
--   A positive finite set distance has a positive real value.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L52-L55
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L52-L55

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

theorem Besicovitch.setEDist_toReal_pos {Y : Type*} [PseudoMetricSpace Y] {u v : Set Y}
    (hu : u.Nonempty) (hv : v.Nonempty) (hpos : 0 < setEDist u v) :
    0 < (setEDist u v).toReal := by sorry
