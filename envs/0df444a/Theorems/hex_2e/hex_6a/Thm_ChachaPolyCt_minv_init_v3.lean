-- Prove2me | Theorems.hex_2e.hex_6a.Thm_ChachaPolyCt_minv_init_v3
-- name    : ChachaPolyCt.minv_init_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T19:33:11.05055+00:00
-- url     : https://prove2.me/theorems/2e6ae659-1bac-56f1-9149-790a6bbfaed7
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv_v3 holds at a start state
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the `init` clause of `HeapOk_v2` for the representation `MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`).
--
--   **Statement.** For every environment `env`, state `s` and numbers `R b n t I T`: if `HeapInit s` and `HeapEnvOk_v2 env s` hold, `b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail`, the mapped bytes of `s` below 2^48 lie in at most `I` intervals of total length at most `T` (`MappedWithin`), and `HeapVaFits R n t I T`, then `MInv_v3 env [] R b n t s`.
--
--   With `ChachaPolyCt.minv_frame_v3` and the six call statements `ChachaPolyCt.minv_<call>Ok_v3`, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2` (the reachable states satisfy `MInv_v3`).
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation MInv_v3 holds at a start state (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

open ChachaPolyCt

theorem ChachaPolyCt.minv_init_v3 :
    ∀ env s R b n t I T, HeapInit s → HeapEnvOk_v2 env s →
      b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T →
      HeapVaFits R n t I T → MInv_v3 env [] R b n t s := by
  sorry
