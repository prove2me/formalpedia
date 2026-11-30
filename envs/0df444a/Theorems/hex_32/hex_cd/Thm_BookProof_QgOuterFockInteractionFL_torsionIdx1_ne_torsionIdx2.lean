-- Prove2me | Theorems.hex_32.hex_cd.Thm_BookProof_QgOuterFockInteractionFL_torsionIdx1_ne_torsionIdx2
-- name    : BookProof.QgOuterFockInteractionFL.torsionIdx1_ne_torsionIdx2
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:26:51.5263+00:00
-- url     : https://prove2.me/theorems/32cdb7c1-46d4-4f32-ab88-d8934c740098
-- title:
--   `BookProof.QgOuterFockInteractionFL.torsionIdx1_ne_torsionIdx2` {m : Fin 64} (hm : torsionMu m ≠ torsionNu m) : torsionIdx1 m ≠ torsionIdx2 m
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockInteractionFL`.
--
--   `BookProof.QgOuterFockInteractionFL.torsionIdx1_ne_torsionIdx2` {m : Fin 64} (hm : torsionMu m ≠ torsionNu m) : torsionIdx1 m ≠ torsionIdx2 m
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockInteractionFL.torsionIdx1_ne_torsionIdx2`.

-- Generated from ChapterQgOuterFockInteractionFL.lean — theorem BookProof.QgOuterFockInteractionFL.torsionIdx1_ne_torsionIdx2
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
open BookProof.Qg3DGaugeEsa
open BookProof.QgOuterFockInteractionFL



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine

noncomputable section

variable (F : QgFamily)

theorem BookProof.QgOuterFockInteractionFL.torsionIdx1_ne_torsionIdx2 {m : Fin 64} (hm : torsionMu m ≠ torsionNu m) :
    torsionIdx1 m ≠ torsionIdx2 m := by sorry
