-- Prove2me | Theorems.hex_23.hex_26.Thm_Scott1982_InfoSys_lambdaSystem_con_axioms
-- name    : Scott1982.InfoSys.lambdaSystem_con_axioms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:24:36.590328+00:00
-- url     : https://prove2.me/theorems/2326c16f-8e20-41d8-93c3-dcad61f8adf1
-- title:
--   Info Sys: lambda System con axioms
-- statement:
--   Def 2.1 progress: `con_subset`, `con_sing`, `ent_bot`, `ent_refl`;
--   `ent_con` for bot/atom; `ent_con`/`ent_trans` on `funTok` remain.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L992-L1001
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L992-L1001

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

theorem Scott1982.InfoSys.lambdaSystem_con_axioms :
    (∀ {u v : Finset (LamToken A)}, LamTokenCon A u → v ⊆ u → LamTokenCon A v) ∧
      (∀ p : LamToken A, LamTokenCon A {p}) ∧
        (∀ {u : Finset (LamToken A)}, LamTokenCon A u → LamTokenEnt A u (lamBot A)) ∧
          (∀ {u : Finset (LamToken A)} {p : LamToken A},
            LamTokenCon A u → p ∈ u → LamTokenEnt A u p) := by sorry
