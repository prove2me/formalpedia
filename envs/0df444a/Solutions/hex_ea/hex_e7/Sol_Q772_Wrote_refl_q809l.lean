-- Prove2me | solution 1 for Q772.Wrote.refl_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:32.09509+00:00
-- url     : https://prove2.me/submissions/5b445226-2207-4526-84c2-99f48e20244d

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.refl_q809l_oai (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩


end Q772
end

theorem solution : type_of% @Q772.Wrote.refl_q809l_oai := @Q772.Wrote.refl_q809l_oai
