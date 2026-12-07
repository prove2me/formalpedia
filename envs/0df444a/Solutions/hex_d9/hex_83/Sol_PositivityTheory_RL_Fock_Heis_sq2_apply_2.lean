-- Prove2me | solution 2 for PositivityTheory.RL.Fock.Heis.sq2_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:23.28791+00:00
-- url     : https://prove2.me/submissions/379fe170-0c5d-41b6-a985-366cc6a5fa4c

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L)
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
theorem solution (a b : ℂ) : sq2 a b = star a * b := by 
  rfl
