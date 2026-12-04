-- Prove2me | solution 1 for Formalism.L2.Col.hxG_toGLb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:52.968388+00:00
-- url     : https://prove2.me/submissions/c31f43ff-bfa1-4969-886c-83913a89b278

import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Theorems.hex_10.hex_7d.Thm_Formalism_L2_Col_hxm_crd_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) (hi : i ≤ D.R.m) (γ : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D i hi)) :
    Formalism.L2.Herm.toGLb (D.sp.X i).frame (hxG i hi γ).1 = Formalism.L2.Forms.reGL (CF.rankN D i hi).symm _ γ.1 := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  show LinearMap.toMatrixAlgEquiv (D.sp.X i).frame (((hxG i hi γ).1 : (D.sp.X i).V ≃ₗ[D.host.E] (D.sp.X i).V) :
    (D.sp.X i).V →ₗ[D.host.E] (D.sp.X i).V) a b = γ.1.1 (finCongr (CF.rankN D i hi) a) (finCongr (CF.rankN D i hi) b)
  rw [LinearMap.toMatrixAlgEquiv_apply]
  have h1 : (D.sp.X i).frame.repr ((hxG i hi γ).1 ((D.sp.X i).frame b)) a =
      CF.crdN D i hi ((hxG i hi γ).1 ((D.sp.X i).frame b)) (finCongr (CF.rankN D i hi) a) := by
    show _ = (D.sp.X i).frame.equivFun _ ((finCongr (CF.rankN D i hi)).symm (finCongr (CF.rankN D i hi) a))
    rw [Equiv.symm_apply_apply]
    rfl
  refine Eq.trans h1 ?_
  rw [hxG_crd, hxm_crd_frame, Matrix.mulVec_single_one]
  rfl
end Formalism.L2.Col
