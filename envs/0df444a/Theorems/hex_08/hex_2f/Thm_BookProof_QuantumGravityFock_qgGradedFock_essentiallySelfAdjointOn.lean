-- Prove2me | Theorems.hex_08.hex_2f.Thm_BookProof_QuantumGravityFock_qgGradedFock_essentiallySelfAdjointOn
-- name    : BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:37:37.041954+00:00
-- url     : https://prove2.me/theorems/082fea70-05dd-43a0-b7f9-18c5ad35e22b
-- title:
--   `BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn` (omega g : ℕ → ℝ) : EssentiallySelfAdjointOn (lpFiniteModes GradedIdx) ((lpFiniteModes GradedIdx).subtype.comp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn` (omega g : ℕ → ℝ) : EssentiallySelfAdjointOn (lpFiniteModes GradedIdx) ((lpFiniteModes GradedIdx).subtype.comp (qgGradedHam omega g))
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Mathlib
import Definitions.hex_62.hex_ed.Def_ChapterQuantumGravityFock
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.qgGradedFock_essentiallySelfAdjointOn (omega g : ℕ → ℝ) :
    EssentiallySelfAdjointOn (lpFiniteModes GradedIdx)
      ((lpFiniteModes GradedIdx).subtype.comp (qgGradedHam omega g)) := by sorry
