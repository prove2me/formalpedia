-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P5.continuous_fsv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:31.278772+00:00
-- url     : https://prove2.me/submissions/d943d598-9ac0-419b-9ccb-8f1a3820fa73

import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_c7.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqOfContinuousOffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
theorem solution (s : ℂ) : Continuous (fsv s) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold fsv; first | fun_prop | continuity | measurability | simp_all | aesop)
