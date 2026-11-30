-- Prove2me | solution 2 for Scott1982.InfoSys.LamTokenCon_empty
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:00:43.558312+00:00
-- url     : https://prove2.me/submissions/a2be070e-b43a-4a94-833f-db29585ee01a

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem LamCon_empty : LamCon A (∅ : Finset (RawLamToken α)) :=
  ⟨0, by
    change lamAtomFinset ∅ ∈ A.Con ∧ lamFunFinset ∅ = ∅
    rw [lamAtomFinset_empty, lamFunFinset_empty]
    exact ⟨A.con_empty, rfl⟩⟩

theorem lamForgetFinset_empty : lamForgetFinset A (∅ : Finset (LamToken A)) = ∅ :=
  rfl

theorem solution : LamTokenCon A (∅ : Finset (LamToken A)) := by
  simpa [LamTokenCon, lamForgetFinset_empty] using LamCon_empty A
