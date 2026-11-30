-- Prove2me | solution 1 for Scott1982.InfoSys.mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:55.84405+00:00
-- url     : https://prove2.me/submissions/b0d04b91-b8ae-42c7-ae34-527bb64f763e

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
namespace Scott1982.InfoSys
theorem _root_.solution {A : InfoSys α} {u : Finset α} {x : A.Element} :
    x ∈ A.basicOpen u ↔ ↑u ⊆ x.carrier := Iff.rfl
end Scott1982.InfoSys
