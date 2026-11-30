-- Prove2me | solution 1 for Scott1982.InfoSys.LamTokenCon_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:56.078506+00:00
-- url     : https://prove2.me/submissions/08bd1b68-4984-47ce-89db-a886aa4114e2

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_f7.hex_d1.Thm_Scott1982_InfoSys_LamCon_empty
import Theorems.hex_08.hex_5f.Thm_Scott1982_InfoSys_lamForgetFinset_empty
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution : LamTokenCon A (∅ : Finset (LamToken A)) := by
  simpa [LamTokenCon, lamForgetFinset_empty] using LamCon_empty A
end Scott1982.InfoSys
