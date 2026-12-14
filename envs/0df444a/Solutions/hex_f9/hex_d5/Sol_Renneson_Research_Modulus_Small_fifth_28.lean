-- Prove2me | solution 1 for Renneson.Research.Modulus.Small.fifth_28
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:33:31.429695+00:00
-- url     : https://prove2.me/submissions/343c7be9-7d8f-46ed-96ba-8e1f060d46be

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

section -- FormalReduction.Certificates
namespace Research.Modulus.Small

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem fifth_28 : classified 28 = true := by decide +kernel

end Research.Modulus.Small
end

end Renneson

theorem solution : type_of% @Renneson.Research.Modulus.Small.fifth_28 := @Renneson.Research.Modulus.Small.fifth_28
