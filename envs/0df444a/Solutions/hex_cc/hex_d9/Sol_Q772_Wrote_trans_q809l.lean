-- Prove2me | solution 1 for Q772.Wrote.trans_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:34.727943+00:00
-- url     : https://prove2.me/submissions/4aff5b19-6cd0-4064-bf71-51ce65c503d4

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.trans_q809l_oai {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩


end Q772
end

theorem solution : type_of% @Q772.Wrote.trans_q809l_oai := @Q772.Wrote.trans_q809l_oai
