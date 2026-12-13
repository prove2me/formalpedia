-- Prove2me | Theorems.hex_15.hex_41.Thm_Arm64Ct_read32_write32_same
-- name    : Arm64Ct.read32_write32_same
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.936959+00:00
-- url     : https://prove2.me/theorems/1541331d-1b97-56c5-99de-2a7f41e08a26
-- title:
--   Reading back a 32-bit write
-- statement:
--   `(m.write32 a v).read32 a = v`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read32_write32_same (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  sorry
