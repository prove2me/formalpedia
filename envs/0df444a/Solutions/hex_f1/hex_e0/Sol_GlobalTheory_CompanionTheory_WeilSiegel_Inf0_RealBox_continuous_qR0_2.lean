-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WeilSiegel.Inf0.RealBox.continuous_qR0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:02.681556+00:00
-- url     : https://prove2.me/submissions/aa716338-f568-4126-b65e-46ac8edb0698

import Mathlib
import Definitions.hex_3c.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoreR
import Definitions.hex_3d.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBoxVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology GlobalTheory.CompanionTheory.WeilSiegel.Inf0
open scoped ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Inf0 GlobalTheory.CompanionTheory.WeilSiegel.Inf0.RealBox
variable {P ι : Type}
theorem solution [Fintype ι] (A : P → Matrix ι ι ℝ) : Continuous (qR0 A) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
