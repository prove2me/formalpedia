-- Prove2me | Theorems.hex_40.hex_b0.Thm_BookProof_Qg3DGaugeEsa_qg3DElliptic_essentiallySelfAdjointOn_core
-- name    : BookProof.Qg3DGaugeEsa.qg3DElliptic_essentiallySelfAdjointOn_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T19:32:53.7789+00:00
-- url     : https://prove2.me/theorems/40b0846c-c406-4966-a309-e58924ea6fb7
-- title:
--   The Lean 4 theorem `qg3DElliptic_essentiallySelfAdjointOn_core` in the `ChapterQg3DGaugeEsa` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `qg3DElliptic_essentiallySelfAdjointOn_core` in the `ChapterQg3DGaugeEsa` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterQg3DGaugeEsa.lean

-- Generated from ChapterQg3DGaugeEsa.lean — theorem BookProof.Qg3DGaugeEsa.qg3DElliptic_essentiallySelfAdjointOn_core
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.HermiteProductCore
open BookProof.QuantumGravity3DGauge
open BookProof.YangMillsHermite
open BookProof.Qg3DGaugeEsa



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.QuantumGravity3DGauge
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.Qg3DGaugeEsa.qg3DElliptic_essentiallySelfAdjointOn_core :
    EssentiallySelfAdjointOn (polyGaussCore (d := 84))
      (qg3DEllipticHamiltonian (coreRepPoly 84)) := by sorry
