-- Prove2me | Theorems.hex_26.hex_6e.Thm_Besicovitch_setEDist_ne_top
-- name    : Besicovitch.setEDist_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:48.313483+00:00
-- url     : https://prove2.me/theorems/266edec1-8884-5ea3-a718-9b5efac06d9f
-- title:
--   Besicovitch: set EDist ne top
-- statement:
--   Two nonempty sets in a metric space have finite extended distance.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L45-L49
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L45-L49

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

theorem Besicovitch.setEDist_ne_top {Y : Type*} [PseudoMetricSpace Y] {u v : Set Y}
    (hu : u.Nonempty) (hv : v.Nonempty) : setEDist u v ≠ ∞ := by sorry
