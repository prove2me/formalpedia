-- Prove2me | solution 3 for GroundTheory.Automorphic.CuspidalSpectrum.infFinEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:24:14.755533+00:00
-- url     : https://prove2.me/submissions/c766ed4a-b376-4ec0-a745-66522ec463ca

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (p : archGroup K n × AdelicGLn.FiniteAdelicGL K n) :
    infFinEquiv K n p = infEmb K n p.1 * finEmb K n p.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold infFinEquiv; try unfold infEmb; try unfold finEmb; first | rfl | simp_all | ring | omega | grind | aesop)
