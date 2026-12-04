-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.ext_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:11:39.614351+00:00
-- url     : https://prove2.me/submissions/c1b60e5a-5208-44eb-aa54-c801c125c2ca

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
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {g g' : AdelicGLn.AdelicGL K n} (h1 : infPart K n g = infPart K n g')
    (h2 : finPart K n g = finPart K n g') : g = g' := by
  rw [← infEmb_infPart_mul_finEmb_finPart g, ← infEmb_infPart_mul_finEmb_finPart g', h1, h2]
end GroundTheory.Automorphic.CuspidalSpectrum
