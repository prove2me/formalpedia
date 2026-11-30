-- Prove2me | Theorems.hex_14.hex_3a.Thm_Erdos274_Palomar_herzog_schonheim_solvable
-- name    : Erdos274.Palomar.herzog_schonheim_solvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:20.847677+00:00
-- url     : https://prove2.me/theorems/143a335f-fb92-59b1-b403-ea09c768c5d6
-- title:
--   Palomar: herzog schonheim solvable
-- statement:
--   The Palomar construction uses the herzog schonheim solvable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Solution.lean#L21-L25
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Solution.lean#L21-L25

module
public import Definitions.hex_0a.hex_32.Def_Erdos274_KnownCases_Solvable
public import Definitions.hex_dc.hex_93.Def_Erdos274_Solution
set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise Cardinal
open Erdos274 Erdos274.Palomar

theorem Erdos274.Palomar.herzog_schonheim_solvable {G : Type*} [Group G]
    [Group.IsSolvable G] (hG : 1 < ENat.card G) {ι : Type*} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : Group.ExactCovering G ι) :
    ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by sorry
