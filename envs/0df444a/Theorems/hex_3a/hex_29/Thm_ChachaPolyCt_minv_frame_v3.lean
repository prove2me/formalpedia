-- Prove2me | Theorems.hex_3a.hex_29.Thm_ChachaPolyCt_minv_frame_v3
-- name    : ChachaPolyCt.minv_frame_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T19:33:10.418323+00:00
-- url     : https://prove2.me/theorems/3a295504-ffa3-5edf-b1cf-1f65d87d2f3d
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv_v3 survives other code's work
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the `frame` clause of `HeapOk_v2` for the representation `MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`).
--
--   **Statement.** For every environment `env`, live list `L`, numbers `R b n t` and states `s s'`: if `MInv_v3 env L R b n t s` and `HeapFrame env L s s'` (other code changed only bytes of live blocks, of `env.others` and of image statics other than the allocator's and the frozen ones, and kept every permission, the program break, the physical budget and the thread pointer), then `MInv_v3 env L R b n t s'`.
--
--   With `ChachaPolyCt.minv_init_v3` and the six call statements `ChachaPolyCt.minv_<call>Ok_v3`, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation MInv_v3 survives other code's work between calls (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

open ChachaPolyCt

theorem ChachaPolyCt.minv_frame_v3 :
    ∀ env L R b n t s s', MInv_v3 env L R b n t s → HeapFrame env L s s' →
      MInv_v3 env L R b n t s' := by
  sorry
