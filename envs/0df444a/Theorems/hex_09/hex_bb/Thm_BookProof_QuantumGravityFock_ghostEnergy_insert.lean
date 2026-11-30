-- Prove2me | Theorems.hex_09.hex_bb.Thm_BookProof_QuantumGravityFock_ghostEnergy_insert
-- name    : BookProof.QuantumGravityFock.ghostEnergy_insert
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:36:51.055969+00:00
-- url     : https://prove2.me/theorems/09bb2419-032c-482b-ae0f-60432bc4c32d
-- title:
--   `BookProof.QuantumGravityFock.ghostEnergy_insert` {g : ℕ → ℝ} {a : ℕ} {α : FermConf} (h : a ∉ α) : ghostEnergy g (insert a α) = g a + ghostEnergy g α
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.ghostEnergy_insert` {g : ℕ → ℝ} {a : ℕ} {α : FermConf} (h : a ∉ α) : ghostEnergy g (insert a α) = g a + ghostEnergy g α
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.ghostEnergy_insert`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.ghostEnergy_insert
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
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
open BookProof.YangMillsGhost
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.ghostEnergy_insert {g : ℕ → ℝ} {a : ℕ} {α : FermConf} (h : a ∉ α) :
    ghostEnergy g (insert a α) = g a + ghostEnergy g α := by sorry
