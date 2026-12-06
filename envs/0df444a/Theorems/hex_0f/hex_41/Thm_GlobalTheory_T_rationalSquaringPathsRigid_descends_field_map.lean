-- Prove2me | Theorems.hex_0f.hex_41.Thm_GlobalTheory_T_rationalSquaringPathsRigid_descends_field_map
-- name    : GlobalTheory.T.rationalSquaringPathsRigid_descends_field_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:37.120555+00:00
-- url     : https://prove2.me/theorems/0f41816d-8be0-59ed-9374-9292785129ee
-- title:
--   T: rational Squaring Paths Rigid descends field map
-- statement:
--   The T construction uses the rational Squaring Paths Rigid descends field map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSquaringPathsRigidDescendsFieldMapStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSquaringPathsRigidDescendsFieldMapStatement.lean#L13-L14

import Mathlib
import Definitions.hex_4f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidDescendsFieldMap
import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_0e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidDescendsFieldMapStatement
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalSquaringPathsRigid_descends_field_map : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G], ∀ (F Ω : Type) [Field F] [Field Ω] (φ : F →+* Ω) (b : Sp F ⟶ S), RatRigid G (spMap φ ≫ b) → RatRigid G b := by sorry
