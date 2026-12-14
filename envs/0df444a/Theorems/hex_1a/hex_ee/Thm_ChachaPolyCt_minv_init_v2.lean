-- Prove2me | Theorems.hex_1a.hex_ee.Thm_ChachaPolyCt_minv_init_v2
-- name    : ChachaPolyCt.minv_init_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T12:33:32.779832+00:00
-- url     : https://prove2.me/theorems/1aeee414-1197-5160-9d84-7b898a8ef57a
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv_v2 holds at a start state
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the `init` clause of `HeapOk_v2` for the representation `MInv_v2` (bundle `Def_ChachaPolyCt_MInv_v2`).
--
--   **Statement.** For every environment `env`, state `s` and numbers `R b n t I T`: if `HeapInit s` and `HeapEnvOk_v2 env s` hold, `b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail`, the mapped bytes of `s` below 2^48 lie in at most `I` intervals of total length at most `T` (`MappedWithin`), and `HeapVaFits R n t I T`, then `MInv_v2 env [] R b n t s`.
--
--   With `ChachaPolyCt.minv_frame_v2` and the six call statements `ChachaPolyCt.minv_<call>Ok_v2`, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2` (the reachable states satisfy `MInv_v2`).
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation MInv_v2 holds at a start state (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

open ChachaPolyCt

theorem ChachaPolyCt.minv_init_v2 :
    ∀ env s R b n t I T, HeapInit s → HeapEnvOk_v2 env s →
      b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T →
      HeapVaFits R n t I T → MInv_v2 env [] R b n t s := by
  sorry
