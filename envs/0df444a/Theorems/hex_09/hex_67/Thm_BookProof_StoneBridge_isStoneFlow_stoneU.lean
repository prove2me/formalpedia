-- Prove2me | Theorems.hex_09.hex_67.Thm_BookProof_StoneBridge_isStoneFlow_stoneU
-- name    : BookProof.StoneBridge.isStoneFlow_stoneU
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-18T01:09:13.359972+00:00
-- url     : https://prove2.me/theorems/09674018-05cf-451b-be88-e7a449bccf4c
-- title:
--   The Lean 4 theorem `isStoneFlow_stoneU` in the `ChapterStoneBridge` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `isStoneFlow_stoneU` in the `ChapterStoneBridge` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterStoneBridge.lean

import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
-- Generated from ChapterStoneBridge.lean — theorem BookProof.StoneBridge.isStoneFlow_stoneU
import Mathlib
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_2e.hex_80.Def_ChapterRitzCertificate
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.StoneBridge






open Filter Topology
open scoped InnerProductSpace


open BookProof.FarisLavine BookProof.EsaClosure BookProof.YangMillsFriedrichs
open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]










variable [CompleteSpace F]

theorem BookProof.StoneBridge.isStoneFlow_stoneU (T : UnboundedSelfAdjoint F) : IsStoneFlow T T.stoneU := by sorry
