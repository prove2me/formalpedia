-- Prove2me | solution 1 for QEC.Coding.ExpanderCodes.QuaternionGenerators.pslRight_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:49:34.561174+00:00
-- url     : https://prove2.me/submissions/53beb18c-fd6a-42cf-bc73-f4a3dd326a2c

import Definitions.hex_0b.hex_b2.Def_QEC_Coding_ExpanderCodes_QuaternionSpecialization
import Definitions.hex_3f.hex_5b.Def_QEC_Coding_ExpanderCodes_QuadraticTorusIndex
import Definitions.hex_ee.hex_ab.Def_QEC_Coding_ExpanderCodes_QuaternionPSLGenerators
import Theorems.hex_f2.hex_c0.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_toPGL_pslLeft
import Theorems.hex_50.hex_bf.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_toPGL_pslRight
import Theorems.hex_4c.hex_7a.Thm_QEC_Coding_ExpanderCodes_ProjectiveDeterminant_toPGL_liftToPSL
import Theorems.hex_0b.hex_b6.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_indexedRight_inverse
import Theorems.hex_85.hex_13.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_projectiveMatrixEquiv_mk
import Theorems.hex_4b.hex_51.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_torusIndexMap_mk
import Theorems.hex_05.hex_27.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_val_alphaUnit
import Theorems.hex_ca.hex_02.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_val_baseUnit
import Theorems.hex_66.hex_d4.Thm_QEC_Coding_ExpanderCodes_QuaternionGenerators_val_primeUnit
attribute [local simp] QEC.Coding.ExpanderCodes.ProjectiveDeterminant.toPGL_liftToPSL
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.projectiveMatrixEquiv_mk
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.torusIndexMap_mk
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.val_alphaUnit
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.val_baseUnit
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.val_primeUnit


attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.toPGL_pslLeft
attribute [local simp] QEC.Coding.ExpanderCodes.QuaternionGenerators.toPGL_pslRight

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.ExpanderCodes QEC.Coding.ExpanderCodes.QuaternionGenerators
universe u v
variable {F : Type u} {K : Type v} [Field F] [Field K]
variable (f : F →+* K) (epsilon : F) (r y s i : K)
  (hEpsilon : epsilon ≠ 0) (hRoot : r ^ 2 = f epsilon)
  (hR : r ≠ 0) (hTwoF : (2 : F) ≠ 0) (hY : y ≠ 0)
  (hOne : 1 + y ≠ 0) (hTwo : (2 : K) ≠ 0)
  (hRatio : s ^ 2 = y / (1 + y)) (hI : i ^ 2 = -1)
local notation "E" => projectiveMatrixEquivOfRoot (f epsilon) r y hRoot hR hOne hTwo
local notation "L" => indexedLeft f epsilon y hTwoF hY hOne hTwo
local notation "R" => indexedRight f epsilon y hEpsilon hTwoF hY hOne hTwo
include hEpsilon hRatio hI
local notation "PL" => pslLeft f epsilon r y s i hEpsilon hRoot hR hTwoF
  hY hOne hTwo hRatio hI
local notation "PR" => pslRight f epsilon r y s i hEpsilon hRoot hR hTwoF
  hY hOne hTwo hRatio hI
namespace QEC.Coding.ExpanderCodes.QuaternionGenerators
theorem _root_.solution (t : TorusIndex epsilon) : PR t = (PR t)⁻¹ := by
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  simp only [toPGL_pslRight, map_inv]
  simpa only [map_inv] using congrArg E
    (indexedRight_inverse f epsilon y hEpsilon hTwoF hY hOne hTwo t)
end QEC.Coding.ExpanderCodes.QuaternionGenerators
