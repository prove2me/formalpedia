-- Prove2me | solution 2 for BookProof.ScalaronEsa.mem_ccSchwartz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:44.742227+00:00
-- url     : https://prove2.me/submissions/c62bd045-7b64-40d4-8cef-1b622acc64eb

-- Generated from ChapterScalaronCoreEsa.lean — theorem BookProof.ScalaronEsa.mem_ccSchwartz
import Mathlib
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.ScalaronEsa


open Filter Topology MeasureTheory SchwartzMap


open BookProof.StrichartzWave BookProof.FarisLavine BookProof.Starobinsky
open BookProof.QuantumGravityDensitized BookProof.StoneBridge BookProof.NavierStokesFlow
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
theorem solution {f : 𝓢(E, ℂ)} :
    f ∈ ccSchwartz E ↔ HasCompactSupport (f : E → ℂ) := by 
  exact Iff.rfl
