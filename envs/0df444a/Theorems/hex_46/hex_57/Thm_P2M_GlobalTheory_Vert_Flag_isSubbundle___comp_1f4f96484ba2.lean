-- Prove2me | Theorems.hex_46.hex_57.Thm_P2M_GlobalTheory_Vert_Flag_isSubbundle___comp_1f4f96484ba2
-- name    : P2M_GlobalTheory_Vert_Flag_isSubbundle___comp_1f4f96484ba2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:04.361688+00:00
-- url     : https://prove2.me/theorems/46573ee5-ccdd-5eba-be09-cca2ce9c49a0
-- title:
--   P2 M Global Theory Vert Flag is Subbundle   comp 1f4f96484ba2: P2 M Global Theory Vert Flag is Subbundle   comp 1f4f96484ba2
-- statement:
--   The P2 M Global Theory Vert Flag is Subbundle   comp 1f4f96484ba2 construction uses the P2 M Global Theory Vert Flag is Subbundle   comp 1f4f96484ba2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagExtensionOfSubbundle.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagExtensionOfSubbundle.lean#L11-L17

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagExtensionOfSubbundle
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Flag

theorem P2M_GlobalTheory_Vert_Flag_isSubbundle___comp_1f4f96484ba2 {X : Scheme.{0}} {E K : X.Modules} {i : K ⟶ E} {r : ℕ}
    (hi : IsSubbundle i) (fl : Vert.Flag K r) (j : Fin (r + 1)) : IsSubbundle (fl.ι j ≫ i) := by sorry

alias «GlobalTheory».«Vert».«Flag».«isSubbundle_ι_comp» := P2M_GlobalTheory_Vert_Flag_isSubbundle___comp_1f4f96484ba2
