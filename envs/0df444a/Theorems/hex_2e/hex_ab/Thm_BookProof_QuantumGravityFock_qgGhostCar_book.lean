-- Prove2me | Theorems.hex_2e.hex_ab.Thm_BookProof_QuantumGravityFock_qgGhostCar_book
-- name    : BookProof.QuantumGravityFock.qgGhostCar_book
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:36:34.61264+00:00
-- url     : https://prove2.me/theorems/2eabf178-93ce-44ee-b041-97ccf7e1c15b
-- title:
--   `BookProof.QuantumGravityFock.qgGhostCar_book` (a b : Fin qgGhostModes) (z : QGGraded) : ghostOp (fermAnn a.val) (ghostOp (fermCre b.val) z) + ghostOp (fermCre b.val) (ghostOp (fer
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgGhostCar_book` (a b : Fin qgGhostModes) (z : QGGraded) : ghostOp (fermAnn a.val) (ghostOp (fermCre b.val) z) + ghostOp (fermCre b.val) (ghostOp (fermAnn a.val) z) = if a = b then z else 0
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgGhostCar_book`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGhostCar_book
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
import Mathlib
import Definitions.hex_62.hex_ed.Def_ChapterQuantumGravityFock
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.qgGhostCar_book (a b : Fin qgGhostModes) (z : QGGraded) :
    ghostOp (fermAnn a.val) (ghostOp (fermCre b.val) z)
        + ghostOp (fermCre b.val) (ghostOp (fermAnn a.val) z)
      = if a = b then z else 0 := by sorry
