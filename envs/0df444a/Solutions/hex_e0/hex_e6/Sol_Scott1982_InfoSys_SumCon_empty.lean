-- Prove2me | solution 1 for Scott1982.InfoSys.SumCon_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:10:53.813143+00:00
-- url     : https://prove2.me/submissions/7f898724-c479-4ecc-87f4-9cca417ad970

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Theorems.hex_ee.hex_a7.Thm_Scott1982_InfoSys_lftFinset_empty
import Theorems.hex_28.hex_bf.Thm_Scott1982_InfoSys_rhtFinset_empty
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys
theorem _root_.solution : SumCon A B (∅ : Finset (SumToken α β)) :=
  Or.inl ⟨by rw [lftFinset_empty]; exact A.con_empty, by rw [rhtFinset_empty]⟩
end Scott1982.InfoSys
