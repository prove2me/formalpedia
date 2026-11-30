-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.det_diagonal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:57:17.357128+00:00
-- url     : https://prove2.me/submissions/c470c573-766d-4743-816a-a1f69784619b

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (γ : GL (Fin 2) K) :
    AdelicGLn.det K 2 (diagonal K 2 γ) = IdeleGroup.diagonal K (Matrix.GeneralLinearGroup.det γ) := by
  refine Units.ext ?_
  rw [AdelicGLn.coe_det, IdeleGroup.coe_diagonal]
  have : ((diagonal K 2 γ : AdelicGLn.AdelicGL K 2) : Matrix (Fin 2) (Fin 2) 𝔸[K]) =
      (algebraMap K 𝔸[K]).mapMatrix (γ : Matrix (Fin 2) (Fin 2) K) := by
    ext a b
    rw [AdelicGLn.diagonal_apply]
    rfl
  rw [this, ← RingHom.map_det]
  rfl
end GroundTheory.Automorphic.GL2Classical
