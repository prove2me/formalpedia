-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isRefl_of_det_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:37.590824+00:00
-- url     : https://prove2.me/submissions/9adcb0ca-5e06-4d97-9a44-331b6f69197a

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_62.hex_eb.Thm_GroundTheory_Automorphic_GL2Classical_isRot_or_isRefl
import Theorems.hex_4d.hex_f8.Thm_GroundTheory_Automorphic_GL2Classical_IsRot_det_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {x : archCompact ℚ 2} (h : (kMat x).det.val < 0) : IsRefl x :=
  (isRot_or_isRefl x).resolve_left fun hr => absurd hr.det_pos (not_lt.2 h.le)
end GroundTheory.Automorphic.GL2Classical
