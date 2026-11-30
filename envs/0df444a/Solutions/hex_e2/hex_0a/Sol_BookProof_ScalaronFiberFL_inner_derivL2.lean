-- Prove2me | solution 1 for BookProof.ScalaronFiberFL.inner_derivL2
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-25T06:42:35.994448+00:00
-- url     : https://prove2.me/submissions/8a761438-5fa0-4faf-91c0-bf985136baca

import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_cf.hex_01.Def_ChapterSchrodingerCutoffEsa
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
-- Generated from ChapterScalaronFiberFL.lean — theorem BookProof.ScalaronFiberFL.inner_derivL2
open BookProof.ScalaronEsa
open BookProof.ScalaronFiberFL



open MeasureTheory SchwartzMap
open BookProof.StrichartzWave
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallEsaSemibounded BookProof.WallEsaBddBelow
open BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.SchrodingerCutoff BookProof.FriedrichsExtension

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (W : WallPot) (s : ℝ)
theorem solution (f g : ccSchwartz ℝ) :
    (inner ℂ ((ccEquiv ℝ f : ccDomain ℝ) : L2R) (derivL2 g) : ℂ)
      = ∫ y : ℝ, (starRingEnd ℂ) ((f : 𝓢(ℝ, ℂ)) y)
          * deriv ((g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) y := by
  change inner ℂ ((f : 𝓢(ℝ, ℂ)).toLp 2 (volume : Measure ℝ))
    ((SchwartzMap.derivCLM ℂ ℂ (g : 𝓢(ℝ, ℂ))).toLp 2 (volume : Measure ℝ)) = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (f : 𝓢(ℝ, ℂ)) 2 volume,
    SchwartzMap.coeFn_toLp (SchwartzMap.derivCLM ℂ ℂ (g : 𝓢(ℝ, ℂ))) 2 volume] with x hx1 hx2
  rw [hx1, hx2, SchwartzMap.derivCLM_apply]
  simp [mul_comm]
