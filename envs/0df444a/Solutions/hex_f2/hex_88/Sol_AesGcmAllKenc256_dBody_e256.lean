-- Prove2me | solution 1 for AesGcmAllKenc256.dBody_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:22.301074+00:00
-- url     : https://prove2.me/submissions/916233b4-6375-4d89-beea-1d87816d7172

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001

section
-- module Solutions.AesGcmKencD256.AllKenc256_BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem dBody_e256_oai : wBody.map decode = iBody.map some := by decide +kernel

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.dBody_e256_oai := @AesGcmAllKenc256.dBody_e256_oai
