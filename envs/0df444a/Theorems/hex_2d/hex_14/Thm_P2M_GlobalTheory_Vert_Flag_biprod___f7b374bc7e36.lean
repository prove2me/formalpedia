-- Prove2me | Theorems.hex_2d.hex_14.Thm_P2M_GlobalTheory_Vert_Flag_biprod___f7b374bc7e36
-- name    : P2M_GlobalTheory_Vert_Flag_biprod___f7b374bc7e36
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:05:12.959856+00:00
-- url     : https://prove2.me/theorems/2d147333-7fae-5d1e-9c2a-fb7e03b3774e
-- title:
--   P2 M Global Theory Vert Flag biprod   f7b374bc7e36: P2 M Global Theory Vert Flag biprod   f7b374bc7e36
-- statement:
--   The P2 M Global Theory Vert Flag biprod   f7b374bc7e36 construction uses the P2 M Global Theory Vert Flag biprod   f7b374bc7e36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsColimitCokernelCoforkBiprodMap.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsColimitCokernelCoforkBiprodMap.lean#L104-L105

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Flag
variable {X : Scheme.{0}} {E E₁ E₂ : X.Modules} {N r s : ℕ}
variable (fl : Flag E N)

theorem P2M_GlobalTheory_Vert_Flag_biprod___f7b374bc7e36 (fl₁ : Flag E₁ r) (fl₂ : Flag E₂ s) (i : Fin (r + s + 1)) :
    (fl₁.biprod fl₂).ι i = biprod.map (fl₁.ι (fstIdx r s i)) (fl₂.ι (sndIdx r s i)) := by sorry

alias «GlobalTheory».«Vert».«Flag».«biprod_ι» := P2M_GlobalTheory_Vert_Flag_biprod___f7b374bc7e36
