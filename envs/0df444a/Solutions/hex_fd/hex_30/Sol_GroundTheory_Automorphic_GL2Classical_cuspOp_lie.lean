-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.cuspOp_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:29:34.799918+00:00
-- url     : https://prove2.me/submissions/67bc0cb6-7554-4d48-94de-d1f6471f9b38

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_d8.hex_71.Thm_GroundTheory_Automorphic_GL2Classical_cuspToArch_cuspOp
import Theorems.hex_6f.hex_01.Thm_GroundTheory_Automorphic_GL2Classical_cuspToArch_injective
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cuspOp (B * C - C * B) = cuspOp B * cuspOp C - cuspOp C * cuspOp B := by
  ext ψ : 1
  apply cuspToArch_injective
  rw [cuspToArch_cuspOp, complexOpGL2_lie, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  apply Subtype.ext
  change _ = ((complexOpGL2 B (cuspToArch (cuspOp C ψ)) - complexOpGL2 C (cuspToArch (cuspOp B ψ)) :
    archSmooth ℚ 2) : AdelicGL ℚ 2 → ℂ)
  rw [cuspToArch_cuspOp, cuspToArch_cuspOp]
end GroundTheory.Automorphic.GL2Classical
