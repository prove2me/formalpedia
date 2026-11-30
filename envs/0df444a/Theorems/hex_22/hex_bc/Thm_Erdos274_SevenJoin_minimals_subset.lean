-- Prove2me | Theorems.hex_22.hex_bc.Thm_Erdos274_SevenJoin_minimals_subset
-- name    : Erdos274.SevenJoin.minimals_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:23.117727+00:00
-- url     : https://prove2.me/theorems/22bcd1bc-b98e-47f0-a8af-06f95cf58851
-- title:
--   Seven Join: minimals subset
-- statement:
--   The Seven Join construction uses the minimals subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L72-L73
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L72-L73

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {ι : Type*}

theorem Erdos274.SevenJoin.minimals_subset (S : Finset (ι → ℕ)) : minimals S ⊆ S := by sorry
