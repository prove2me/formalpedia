-- Prove2me | Theorems.hex_0a.hex_82.Thm_Scott1980_Neighborhood_FinalSegment_principal_Ici_le_iff
-- name    : Scott1980.Neighborhood.FinalSegment.principal_Ici_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:00.331475+00:00
-- url     : https://prove2.me/theorems/0a82b86c-fff9-5c47-9369-c6e2f14d8884
-- title:
--   Final Segment: principal Ici le iff
-- statement:
--   The principal finite elements `↑(Ici a)`; the correspondence `a ↦ ↑(Ici a)` is
--   order-*reversing* (`Ici a ⊆ Ici b ↔ b ≤ a`), one of Scott's "finite elements".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise125.lean#L86-L89
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise125.lean#L86-L89

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Definitions.hex_fc.hex_6d.Def_Scott1980_Neighborhood_Exercise125
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.FinalSegment
open NeighborhoodSystem
variable {Δ : Type*} [LinearOrder Δ] [Nonempty Δ]

theorem Scott1980.Neighborhood.FinalSegment.principal_Ici_le_iff (a b : Δ) :
    (finalSegmentSystem Δ).principal (Ici_mem a) ≤ (finalSegmentSystem Δ).principal (Ici_mem b)
      ↔ a ≤ b := by sorry
