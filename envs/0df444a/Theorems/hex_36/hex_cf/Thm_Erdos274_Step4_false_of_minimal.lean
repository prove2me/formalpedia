-- Prove2me | Theorems.hex_36.hex_cf.Thm_Erdos274_Step4_false_of_minimal
-- name    : Erdos274.Step4.false_of_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:43.546122+00:00
-- url     : https://prove2.me/theorems/36cf0454-664f-438e-b7e7-74761179ebe8
-- title:
--   Step4: false of minimal
-- statement:
--   **A least solvable counterexample does not exist.**  `G` is finite and
--   solvable, `C` an exact covering with at least two parts and pairwise distinct
--   indices, and every smaller finite solvable group satisfies HS.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4.lean#L61-L110
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4.lean#L61-L110

module
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight SevenClosure PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]

theorem Erdos274.Step4.false_of_minimal [Finite G] [Group.IsSolvable G] (C : Group.ExactCovering G κ)
    (hκ : 1 < Fintype.card κ) (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hmin : AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G)) :
    False := by sorry
