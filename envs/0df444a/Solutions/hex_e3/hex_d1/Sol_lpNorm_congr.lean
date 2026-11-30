-- Prove2me | solution 1 for lpNorm_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:06:00.65726+00:00
-- url     : https://prove2.me/submissions/d72568e6-638a-4841-b206-b9e9dad80624

import Definitions.hex_dc.hex_fd.Def_SourceProof_787258a2e8bb48fa01d3984c
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm



open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

theorem solution {α ε : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α}
    [NormedAddCommGroup ε] {f g : α → ε} (hfg : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  first
  | exact Prove2MeSourceProof.h_787258a2e8bb48fa01d3984c
  | apply Prove2MeSourceProof.h_787258a2e8bb48fa01d3984c <;> assumption
