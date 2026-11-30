-- Prove2me | solution 1 for GlobalTheory.GaussMean.Trunc.tendsto_cutExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:13.367051+00:00
-- url     : https://prove2.me/submissions/db829f49-50ea-4cbd-a16c-de627f5a73e6

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
namespace GlobalTheory.GaussMean.Trunc
theorem _root_.solution (r : ℝ) : Filter.Tendsto (fun k => cutExp k r) Filter.atTop (nhds (Real.exp (-r))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈r⌉₊] with k hk
  have := Nat.ceil_le.1 hk
  rw [cutExp, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
end GlobalTheory.GaussMean.Trunc
