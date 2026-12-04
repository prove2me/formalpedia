-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.liftCusp_mem_translateSpanCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:15:32.606428+00:00
-- url     : https://prove2.me/submissions/6d6f0c04-bd83-4cf6-8378-a4279c3cb8a2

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
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : liftCusp f ∈ translateSpanCusp f :=
  Submodule.subset_span ⟨1, by show finRepCusp ℚ 2 1 (liftCusp f) = _; rw [map_one, Module.End.one_apply]⟩
end GroundTheory.Automorphic.GL2Classical
