-- Prove2me | Theorems.hex_3a.hex_a8.Thm_Q770_startup_q854s
-- name    : Q770.startup_q854s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T18:57:41.230438+00:00
-- url     : https://prove2.me/theorems/3aa87ef0-f8c6-57ca-9a7d-67ebca500391
-- title:
--   Q770.startup_q854s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk_v2`, carved for this platform from the Lean development *Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q770`, with `open Arm64 Arm64.Process ChachaPolyCt`):
--
--   ```lean
--   theorem startup_q854s {k : St → St} (hk : KernelOk k) {e : St} {Q : St → Prop} (hrun : e.status = .Running)
--       (hev : e.vregs = VRegFile.empty) {B T : Nat} {m0 : Memory} (hb : Base B T m0) (hl : Loaded m0)
--       (S n a0 ne len : Nat) (hS : S = B + 4096) (hS16 : S % 16 = 0) (hn : n < 2 ^ 31)
--       (hargc : m0.read64 (A S) = A n) (hargv0 : m0.read64 (A (S + 8)) = A a0)
--       (ev : Nat → Nat) (henv : ∀ j, j < ne → m0.read64 (A (S + 16 + 8 * n + 8 * j)) = A (ev j) ∧
--         ev j ≠ 0 ∧ ev j < 2 ^ 64)
--       (hend : m0.read64 (A (S + 16 + 8 * n + 8 * ne)) = A 0)
--       (l : List (Nat × Nat)) (AV : Nat) (hAV : AV = S + 16 + 8 * n + 8 * ne + 8)
--       (hlT : AV + 16 * l.length + 8 ≤ T)
--       (haux : ∀ t (h : t < l.length), m0.read64 (A (AV + 16 * t)) = A (l[t]).1 ∧
--         m0.read64 (A (AV + 16 * t + 8)) = A (l[t]).2 ∧ (l[t]).1 ≠ 0 ∧ (l[t]).1 < 2 ^ 64)
--       (hauxe : m0.read64 (A (AV + 16 * l.length)) = A 0)
--       (ha0 : B + 4096 ≤ a0) (haT : a0 + len + 1 ≤ T) (hz : m0.read8 (A (a0 + len)) = 0#8)
--       (F : Nat → Nat) (hF : auxF (fun _ => 0) l = F)
--       (f3 : F 3 = 0x1000040) (f4 : F 4 = 56) (f5 : F 5 = 8) (f6 : F 6 = 4096)
--       (f12 : F 11 = F 12) (f14 : F 13 = F 14) (f23 : F 23 = 0)
--       (r : BitVec 5 → BitVec 64) (ps : PState)
--       (hQ : ∀ r' ps' m', Final B S AV m0 m' → r' 0 = A n → r' 1 = A (S + 8) → r' 30 = P 0x9dac →
--         Q (mk { e with tpidrEl0 := A 0x1011150 } r' (A (S - 48)) (P 0x704) ps' m')) :
--       Reach k (mk e r (A S) (P 0x6c0) ps m0) Q
--   ```
--
--   **Definitions.** The statement is written with `Q770.A`, `Q770.Base`, `Q770.Final`, `Q770.Loaded`, `Q770.P`, `Q770.Reach` and `Q770.St` (definitions bundle `Q854S000` of this split); `Q770.auxF` (definitions bundle `Q854S001` of this split); `Q770.mk` (definitions bundle `Q854S003` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.startOk_and_exitOk_v2` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; ported: q807's startup/exit development, ported to the heap-repair (_v2) statements and the published instance layer; after the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_b5.hex_43.Def_Q854S001
import Definitions.hex_0c.hex_fb.Def_Q854S003

section

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

theorem startup_q854s {k : St → St} (hk : KernelOk k) {e : St} {Q : St → Prop} (hrun : e.status = .Running)
    (hev : e.vregs = VRegFile.empty) {B T : Nat} {m0 : Memory} (hb : Base B T m0) (hl : Loaded m0)
    (S n a0 ne len : Nat) (hS : S = B + 4096) (hS16 : S % 16 = 0) (hn : n < 2 ^ 31)
    (hargc : m0.read64 (A S) = A n) (hargv0 : m0.read64 (A (S + 8)) = A a0)
    (ev : Nat → Nat) (henv : ∀ j, j < ne → m0.read64 (A (S + 16 + 8 * n + 8 * j)) = A (ev j) ∧
      ev j ≠ 0 ∧ ev j < 2 ^ 64)
    (hend : m0.read64 (A (S + 16 + 8 * n + 8 * ne)) = A 0)
    (l : List (Nat × Nat)) (AV : Nat) (hAV : AV = S + 16 + 8 * n + 8 * ne + 8)
    (hlT : AV + 16 * l.length + 8 ≤ T)
    (haux : ∀ t (h : t < l.length), m0.read64 (A (AV + 16 * t)) = A (l[t]).1 ∧
      m0.read64 (A (AV + 16 * t + 8)) = A (l[t]).2 ∧ (l[t]).1 ≠ 0 ∧ (l[t]).1 < 2 ^ 64)
    (hauxe : m0.read64 (A (AV + 16 * l.length)) = A 0)
    (ha0 : B + 4096 ≤ a0) (haT : a0 + len + 1 ≤ T) (hz : m0.read8 (A (a0 + len)) = 0#8)
    (F : Nat → Nat) (hF : auxF (fun _ => 0) l = F)
    (f3 : F 3 = 0x1000040) (f4 : F 4 = 56) (f5 : F 5 = 8) (f6 : F 6 = 4096)
    (f12 : F 11 = F 12) (f14 : F 13 = F 14) (f23 : F 23 = 0)
    (r : BitVec 5 → BitVec 64) (ps : PState)
    (hQ : ∀ r' ps' m', Final B S AV m0 m' → r' 0 = A n → r' 1 = A (S + 8) → r' 30 = P 0x9dac →
      Q (mk { e with tpidrEl0 := A 0x1011150 } r' (A (S - 48)) (P 0x704) ps' m')) :
    Reach k (mk e r (A S) (P 0x6c0) ps m0) Q := by
  sorry

end Q770
end
