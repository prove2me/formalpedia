-- Prove2me | Theorems.hex_1f.hex_4a.Thm_BookProof_ScalaronDensitized_densConf_esa
-- name    : BookProof.ScalaronDensitized.densConf_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:21:30.490108+00:00
-- url     : https://prove2.me/theorems/1f4adf76-ed50-4a47-809e-d6861fcf5a3e
-- title:
--   `BookProof.ScalaronDensitized.densConf_esa` : EssentiallySelfAdjointOn (densConfCore M alpha) ((densConfCore M alpha).subtype.comp (densConfOp M alpha))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.densConf_esa` : EssentiallySelfAdjointOn (densConfCore M alpha) ((densConfCore M alpha).subtype.comp (densConfOp M alpha))
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.densConf_esa`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.densConf_esa
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
open BookProof.QuantumGravityHalfDensity
open BookProof.ScalaronDensitized



open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)

theorem BookProof.ScalaronDensitized.densConf_esa :
    EssentiallySelfAdjointOn (densConfCore M alpha)
      ((densConfCore M alpha).subtype.comp (densConfOp M alpha)) := by sorry
