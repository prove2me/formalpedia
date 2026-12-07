-- Prove2me | solution 2 for BookProof.ScalaronWallEsa.testCc_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:34.628125+00:00
-- url     : https://prove2.me/submissions/3e121b77-7075-4c37-8e6b-034a96dd74ac

-- Generated from ChapterScalaronWallEsa.lean — theorem BookProof.ScalaronWallEsa.testCc_apply
import Mathlib
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
open BookProof.ScalaronWallEsa












open MeasureTheory SchwartzMap Set
open BookProof.FarisLavine BookProof.StrichartzWave BookProof.ScalaronEsa
open BookProof.Starobinsky BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.WeakSecondDeriv

noncomputable section
theorem solution {g : ℝ → ℝ} (hg : IsTestFun g) (x : ℝ) :
    ((testCc hg : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = ((g x : ℝ) : ℂ) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
