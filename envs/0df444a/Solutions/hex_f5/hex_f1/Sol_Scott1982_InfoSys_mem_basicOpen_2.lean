-- Prove2me | solution 2 for Scott1982.InfoSys.mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:39.132579+00:00
-- url     : https://prove2.me/submissions/de6fe41c-3606-4a7f-acaf-0804dedce903

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem solution {A : InfoSys α} {u : Finset α} {x : A.Element} :
    x ∈ A.basicOpen u ↔ ↑u ⊆ x.carrier := by 
  exact Iff.rfl
