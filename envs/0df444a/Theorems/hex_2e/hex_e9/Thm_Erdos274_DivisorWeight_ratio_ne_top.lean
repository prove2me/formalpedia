-- Prove2me | Theorems.hex_2e.hex_e9.Thm_Erdos274_DivisorWeight_ratio_ne_top
-- name    : Erdos274.DivisorWeight.ratio_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:07.435327+00:00
-- url     : https://prove2.me/theorems/2ee91403-9ed4-4f0a-9afb-4380a7dec602
-- title:
--   Divisor Weight: ratio ne top
-- statement:
--   The Divisor Weight construction uses the ratio ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L87-L87
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L87-L87

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}

theorem Erdos274.DivisorWeight.ratio_ne_top (i : ι) : ratio q i ≠ ⊤ := by sorry
