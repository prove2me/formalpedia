-- Prove2me | Theorems.hex_16.hex_3b.Thm_Erdos274_SevenJoin_mem_minimals
-- name    : Erdos274.SevenJoin.mem_minimals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:51:25.968678+00:00
-- url     : https://prove2.me/theorems/163bae76-d7ae-48d8-8173-e22f42afda42
-- title:
--   Seven Join: mem minimals
-- statement:
--   The Seven Join construction uses the mem minimals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L67-L70
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean#L67-L70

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

theorem Erdos274.SevenJoin.mem_minimals {S : Finset (ι → ℕ)} {x : ι → ℕ} :
    x ∈ minimals S ↔ x ∈ S ∧ ∀ y ∈ S, y ≤ x → y = x := by sorry
