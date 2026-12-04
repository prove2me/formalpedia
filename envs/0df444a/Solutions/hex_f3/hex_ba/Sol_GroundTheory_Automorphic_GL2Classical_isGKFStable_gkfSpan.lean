-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isGKFStable_gkfSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:15:29.314113+00:00
-- url     : https://prove2.me/submissions/ae2dacc2-27a0-404c-a142-b17ae24cfd64

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan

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
theorem _root_.solution (φ : cuspForms ℚ 2) : IsGKFStable (gkfSpan φ) :=
  ⟨fun X v hv => Submodule.mem_sInf.2 fun W hW => hW.1.1 X v (Submodule.mem_sInf.1 hv W hW),
    fun x v hv => Submodule.mem_sInf.2 fun W hW => hW.1.2.1 x v (Submodule.mem_sInf.1 hv W hW),
    fun g v hv => Submodule.mem_sInf.2 fun W hW => hW.1.2.2 g v (Submodule.mem_sInf.1 hv W hW)⟩
end GroundTheory.Automorphic.GL2Classical
