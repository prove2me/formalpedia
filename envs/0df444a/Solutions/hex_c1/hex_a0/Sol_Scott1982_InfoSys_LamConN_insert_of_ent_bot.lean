-- Prove2me | solution 1 for Scott1982.InfoSys.LamConN_insert_of_ent_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:20.774862+00:00
-- url     : https://prove2.me/submissions/3ef48dc0-05af-4a4b-855c-2f9f208ea180

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_02.hex_5e.Thm_Scott1982_InfoSys_LamEntN_con
import Theorems.hex_3b.hex_5d.Thm_Scott1982_InfoSys_LamConN_insert_bot

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {n : ℕ} {u : Finset (RawLamToken α)}
    (ht : LamEntN A n u .bot) : LamConN A n (insert (.bot : RawLamToken α) u) :=
  LamConN_insert_bot A (LamEntN_con A ht)
end Scott1982.InfoSys
