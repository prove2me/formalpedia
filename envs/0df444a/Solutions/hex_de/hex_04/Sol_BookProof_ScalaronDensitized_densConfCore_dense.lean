-- Prove2me | solution 1 for BookProof.ScalaronDensitized.densConfCore_dense
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:05:35.749985+00:00
-- url     : https://prove2.me/submissions/70be2642-7cd6-4bcb-b702-fffff5412e3b

-- Generated from ChapterScalaronDensitizedTransfer.lean — solution of BookProof.ScalaronDensitized.densConfCore_dense
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Theorems.hex_ef.hex_ab.Thm_BookProof_NavierStokesFlow_FockContinuum_boundedEnergyCore_dense
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
open BookProof.ScalaronDensitized




open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)

set_option maxHeartbeats 1000000 in
theorem solution :
    Dense ((densConfCore M alpha : Submodule ℂ (Lp ℂ 2 qgSrcMeasure)) :
      Set (Lp ℂ 2 qgSrcMeasure)) := boundedEnergyCore_dense qgSrcMeasure (measurable_densConfV M alpha)
