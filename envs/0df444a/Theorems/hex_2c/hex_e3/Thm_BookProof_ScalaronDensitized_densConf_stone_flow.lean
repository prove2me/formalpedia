-- Prove2me | Theorems.hex_2c.hex_e3.Thm_BookProof_ScalaronDensitized_densConf_stone_flow
-- name    : BookProof.ScalaronDensitized.densConf_stone_flow
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:22:10.100817+00:00
-- url     : https://prove2.me/theorems/2ce33d8d-1c01-4c2e-bb85-ca4f3ffe1756
-- title:
--   `BookProof.ScalaronDensitized.densConf_stone_flow` : ∃ (T : UnboundedSelfAdjoint (Lp ℂ 2 qgSrcMeasure)) (U : ℝ → (Lp ℂ 2 qgSrcMeasure →L[ℂ] Lp ℂ 2 qgSrcMeasure)), IsSelfAdjointExte
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.densConf_stone_flow` : ∃ (T : UnboundedSelfAdjoint (Lp ℂ 2 qgSrcMeasure)) (U : ℝ → (Lp ℂ 2 qgSrcMeasure →L[ℂ] Lp ℂ 2 qgSrcMeasure)), IsSelfAdjointExtension ((densConfCore M alpha).subtype.comp (densConfOp M alpha)) T.op ∧ IsStoneFlow T U
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.densConf_stone_flow`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.densConf_stone_flow
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.EsaClosure
open BookProof.QuantumGravityHalfDensity
open BookProof.StoneBridge
open BookProof.ScalaronDensitized



open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)
variable {X : Type*} [MeasurableSpace X]

theorem BookProof.ScalaronDensitized.densConf_stone_flow :
    ∃ (T : UnboundedSelfAdjoint (Lp ℂ 2 qgSrcMeasure))
      (U : ℝ → (Lp ℂ 2 qgSrcMeasure →L[ℂ] Lp ℂ 2 qgSrcMeasure)),
      IsSelfAdjointExtension
        ((densConfCore M alpha).subtype.comp (densConfOp M alpha)) T.op ∧ IsStoneFlow T U := by sorry
