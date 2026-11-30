-- Prove2me | Theorems.hex_3b.hex_c1.Thm_Erdos274_DivisorWeight_smooth_pow
-- name    : Erdos274.DivisorWeight.smooth_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:34.392268+00:00
-- url     : https://prove2.me/theorems/3bc129f1-a307-48b1-b9bd-cb74261172b2
-- title:
--   Divisor Weight: smooth pow
-- statement:
--   The Divisor Weight construction uses the smooth pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L246-L251
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L246-L251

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
variable [Fintype ι]
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi
omit [Fintype ι] hqi

theorem Erdos274.DivisorWeight.smooth_pow (i : ι) (k : ℕ) : Smooth q (q i ^ k) := by sorry
