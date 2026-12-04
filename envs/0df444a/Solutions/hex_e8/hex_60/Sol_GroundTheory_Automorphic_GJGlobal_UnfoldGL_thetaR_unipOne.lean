-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.thetaR_unipOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:59:40.637464+00:00
-- url     : https://prove2.me/submissions/445f81c9-6605-48a3-8fde-4ea50ec0f927

import Mathlib
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold
import Theorems.hex_89.hex_19.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_ratMat_mul_unipMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField Filter Topology
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.UnfoldGL
theorem _root_.solution {k : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) (y : AdelicGLn.AdelicGL K n)
    (X : UPos n k → 𝔸[K]) (g : normOneGL K n) :
    thetaR k Φ y (unipOne K n k X * g) = thetaR k Φ y g := by
  refine tsum_congr fun Z => ?_
  congr 1
  rw [Subgroup.coe_mul, Units.val_mul, coe_unipOne, coe_unipGL, ← Matrix.mul_assoc,
    Matrix.mul_assoc (y : Matrix (Fin n) (Fin n) 𝔸[K]), ratMat_mul_unipMatrix Z.2.1]
end GroundTheory.Automorphic.GJGlobal.UnfoldGL
