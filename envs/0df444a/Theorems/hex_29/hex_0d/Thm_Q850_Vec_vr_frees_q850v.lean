-- Prove2me | Theorems.hex_29.hex_0d.Thm_Q850_Vec_vr_frees_q850v
-- name    : Q850.Vec.vr_frees_q850v
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T21:37:34.373023+00:00
-- url     : https://prove2.me/theorems/290d3baf-405f-59af-8634-22939a8233be
-- title:
--   Q850.Vec.vr_frees_q850v (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.DrvTok.cmd_sealv_v3`, `ChachaPolyCt.DrvTok.cmd_openv_v3` and `ChachaPolyCt.DrvTok.cmd_openvd_v3`, carved for this platform from the Lean development *Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q850.Vec`, with `open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New`):
--
--   ```lean
--   theorem vr_frees_q850v (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
--       {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
--       {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
--       (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 W)
--       (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
--       (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64)
--       (h : ∀ V, VE H E C env p s Y kind vs ads ios N Q2 V →
--         TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
--       TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q810D.TokGoalX`, `Q850.Vec.VC`, `Q850.Vec.VE`, `Q850.Vec.VEnv` and `Q850.Vec.vtok` (definitions bundle `Q850V000` of this split).
--
--   **Used by.** The proof of `Q850.Vec.vec_rest_q850v` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model), Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000

section

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vr_frees_q850v (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64)
    (h : ∀ V, VE H E C env p s Y kind vs ads ios N Q2 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  sorry

end Q850.Vec
end
