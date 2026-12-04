-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.finMat_coe_inv_of_finMat_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:21:53.863567+00:00
-- url     : https://prove2.me/submissions/648e2c8d-ee93-4a69-8431-db14b5f375cb

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_34.hex_7f.Thm_GroundTheory_Automorphic_GJGlobal_finMat_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {a : AdelicGLn.AdelicGL K n}
    (ha : finMat (a : Matrix (Fin n) (Fin n) 𝔸[K]) = 1) :
    finMat ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) = 1 := by
  have h : finMat (a : Matrix (Fin n) (Fin n) 𝔸[K]) *
      finMat ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) = 1 := by
    rw [← finMat_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rwa [ha, one_mul] at h
end GroundTheory.Automorphic.GJGlobal
