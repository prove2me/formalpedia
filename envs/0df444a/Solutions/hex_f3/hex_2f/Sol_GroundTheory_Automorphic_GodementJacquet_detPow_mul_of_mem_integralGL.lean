-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.detPow_mul_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:21.554131+00:00
-- url     : https://prove2.me/submissions/8e1fa544-320d-4a2b-8df5-a23bc3dd12e4

import Mathlib
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Definitions.hex_9f.hex_93.Def_GroundTheory_AutomorphicForms_HaarCosets
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Theorems.hex_f7.hex_d9.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_eq_zero_of_mem_integralGL
import Theorems.hex_60.hex_62.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_eq_qs_zpow
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Polynomial ValuativeRel Topology
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (g : GL (Fin n) F) {y : GL (Fin n) F}
    (hy : y ∈ integralGL F n) (s : ℂ) : detPow (g * y) s = detPow g s := by
  have hg : (g : Matrix (Fin n) (Fin n) F).det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  have hy0 : (y : Matrix (Fin n) (Fin n) F).det ≠ 0 := (Matrix.GeneralLinearGroup.det y).ne_zero
  have : ordDet (g * y) = ordDet g := by
    have h := ordDet_eq_zero_of_mem_integralGL hy
    rw [ordDet] at h ⊢
    rw [Units.val_mul, Matrix.det_mul, LocalField.ord_mul hg hy0, h, add_zero]
    rfl
  rw [detPow_eq_qs_zpow, detPow_eq_qs_zpow, this]
end GroundTheory.Automorphic.GodementJacquet
