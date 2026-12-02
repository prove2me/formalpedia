-- Prove2me | Theorems.hex_28.hex_34.Thm_Besicovitch_setEDist_le_edist_of_mem
-- name    : Besicovitch.setEDist_le_edist_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:39.471913+00:00
-- url     : https://prove2.me/theorems/283408b3-e7ab-5562-abcd-cb97053f1e37
-- title:
--   Besicovitch: set EDist le edist of mem
-- statement:
--   The set distance is bounded by the distance between any selected pair of points.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L28-L30
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L28-L30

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

theorem Besicovitch.setEDist_le_edist_of_mem {x y : X} (hx : x ∈ s) (hy : y ∈ t) :
    setEDist s t ≤ edist x y := by sorry
