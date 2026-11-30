-- Prove2me | Theorems.hex_31.hex_28.Thm_Erdos274_DivisorWeight_vec_injOn
-- name    : Erdos274.DivisorWeight.vec_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:19:00.78032+00:00
-- url     : https://prove2.me/theorems/3128d8be-6766-5f59-ba69-631897f50be9
-- title:
--   Divisor Weight: vec inj On
-- statement:
--   The Divisor Weight construction uses the vec inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L231-L234
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L231-L234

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
omit [Fintype ι]

theorem Erdos274.DivisorWeight.vec_injOn [Finite ι] {a b : ℕ} (ha : Smooth q a) (hb : Smooth q b)
    (h : vec q a = vec q b) : a = b := by sorry
