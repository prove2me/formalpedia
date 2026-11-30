-- Prove2me | Theorems.hex_26.hex_43.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDsingletonApproxMap_rel_Ypd_iff
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDsingletonApproxMap_rel_Ypd_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:47:18.193637+00:00
-- url     : https://prove2.me/theorems/26434584-cfc9-5946-a82a-b5e5e2c6d1ad
-- title:
--   Neighborhood System: PDsingleton Approx Map rel Ypd iff
-- statement:
--   **Proposition 7.12 — code form of singleton membership.** `{↑X_n}` relates to `Y_k` iff some
--   index in `dl k` lies above `X_n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L273-L284
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L273-L284

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDsingletonApproxMap_rel_Ypd_iff {n k : ℕ} :
    ((PDsingletonApproxMap (V := V))).rel (P.X n) (V.Ypd P k) ↔
      ∃ b ∈ decodeList k, P.X n ⊆ P.X b := by sorry
