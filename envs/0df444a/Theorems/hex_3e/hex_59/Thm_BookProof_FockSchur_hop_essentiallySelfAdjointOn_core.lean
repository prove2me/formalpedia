-- Prove2me | Theorems.hex_3e.hex_59.Thm_BookProof_FockSchur_hop_essentiallySelfAdjointOn_core
-- name    : BookProof.FockSchur.hop_essentiallySelfAdjointOn_core
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T08:03:24.311196+00:00
-- url     : https://prove2.me/theorems/3e59b1dd-bb6a-4813-9bfd-a5dce8d2028b
-- title:
--   `BookProof.FockSchur.hop_essentiallySelfAdjointOn_core` : EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp hopCol)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockSchurEsa`.
--
--   `BookProof.FockSchur.hop_essentiallySelfAdjointOn_core` : EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp hopCol)
--
--   Formalization note: Lean 4 identifier `BookProof.FockSchur.hop_essentiallySelfAdjointOn_core`.

-- Generated from ChapterFockSchurEsa.lean — theorem BookProof.FockSchur.hop_essentiallySelfAdjointOn_core
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.FockSecondQuantization
open BookProof.FockSchur



open BookProof.FockSecondQuantization BookProof.CoreBounds
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.YangMillsFriedrichs

noncomputable section

variable {col : ℕ → (ℕ →₀ ℂ)} {K : ℝ}

theorem BookProof.FockSchur.hop_essentiallySelfAdjointOn_core :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp hopCol) := by sorry
