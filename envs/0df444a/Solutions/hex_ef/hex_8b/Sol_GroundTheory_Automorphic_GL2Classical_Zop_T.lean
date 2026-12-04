-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Zop_T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:27.394173+00:00
-- url     : https://prove2.me/submissions/cf9f4f2f-56de-4259-9d8a-5e3e5e327de1

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_7e.hex_60.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_translateSpanCusp
import Theorems.hex_27.hex_02.Thm_GroundTheory_Automorphic_GL2Classical_holCoeff_one
import Theorems.hex_85.hex_e6.Thm_GroundTheory_Automorphic_GL2Classical_weightChar_one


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
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {t : cuspForms ℚ 2} (ht : t ∈ translateSpanCusp f) : Zop t = 0 := by
  rw [cuspOp_translateSpanCusp f holCoeff_one ht, weightChar_one, zero_smul]
end GroundTheory.Automorphic.GL2Classical
