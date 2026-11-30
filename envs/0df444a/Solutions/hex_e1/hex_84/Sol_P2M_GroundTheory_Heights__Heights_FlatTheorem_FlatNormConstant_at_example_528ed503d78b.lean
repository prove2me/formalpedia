-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_at_example_528ed503d78b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:18.149056+00:00
-- url     : https://prove2.me/submissions/017a634a-d410-45bf-9a26-f5df58ce901a

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Theorems.hex_73.hex_12.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_exH_isHermitian_20909c37a714
import Theorems.hex_19.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_hypotheses_example_1c1a46abb888

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open Matrix NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace FlatNormConstant
theorem _root_.solution (h : FlatNormConstant.Statement) :
    hodgeNormSq exPoint ![![1, 0]] ![exW] =
      Complex.normSq (frameMatrix ![![1, 0]] ![exW]).det * |exH.det.re| :=
  h 1 1 exH exH_isHermitian exPoint _ _ FlatNormConstant.hypotheses_example.2
end FlatNormConstant
end GroundTheory.Heights₂.Heights.FlatTheorem
