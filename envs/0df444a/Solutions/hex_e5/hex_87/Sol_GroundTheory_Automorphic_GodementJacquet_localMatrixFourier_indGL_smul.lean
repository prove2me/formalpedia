-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_indGL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:48.433413+00:00
-- url     : https://prove2.me/submissions/39b7573f-9a9d-4680-9fcb-4671b51a7384

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Theorems.hex_e1.hex_26.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_smul
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_00.hex_e5.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_natCast
import Theorems.hex_70.hex_87.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_comp_mul_left
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {ψ : AddChar F Circle} (K : Set (GL (Fin m) F))
    (x : GL (Fin m) F) (W : Matrix (Fin m) (Fin m) F) :
    localMatrixFourier ψ (indGL (x • K)) W =
      detPow x (m : ℂ) * localMatrixFourier ψ (indGL K) (W * (x : Matrix (Fin m) (Fin m) F)) := by
  have h := localMatrixFourier_comp_mul_left (ψ := ψ) (indGL K) x⁻¹ W
  rw [inv_inv] at h
  have he : indGL (x • K) = fun Z => indGL K (((x⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * Z) :=
    funext (indGL_smul x K)
  rw [he, h, detPow_natCast, detModulusPow, Complex.real_smul]
  congr 1
  have hinv : LocalField.modulus ((x⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).det =
      (LocalField.modulus (x : Matrix (Fin m) (Fin m) F).det)⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', LocalField.modulus_inv]
  rw [hinv]
  push_cast
  rw [inv_pow, inv_inv]
end GroundTheory.Automorphic.GodementJacquet
