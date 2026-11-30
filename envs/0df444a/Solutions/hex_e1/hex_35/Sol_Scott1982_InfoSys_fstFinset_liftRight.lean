-- Prove2me | solution 1 for Scott1982.InfoSys.fstFinset_liftRight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:13:40.07717+00:00
-- url     : https://prove2.me/submissions/29e2e90e-63e9-4130-bb85-184bdeb52ba2

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Theorems.hex_53.hex_d2.Thm_Scott1982_InfoSys_mem_liftRight

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys
theorem _root_.solution (w : Finset β) :
    fstFinset A B (liftRight A B w) ⊆ ({A.bot} : Finset α) := by
  intro x hx
  rcases (mem_fstFinset A B).1 hx with ⟨p, hp, hbot, hx'⟩
  rcases (mem_liftRight A B).1 hp with ⟨y, _, hp'⟩
  subst hp'
  have : x = A.bot := hx'.symm
  exact Finset.mem_singleton.mpr this
end Scott1982.InfoSys
