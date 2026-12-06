-- Prove2me | Theorems.hex_3f.hex_bd.Thm_GlobalTheory_UnifImmersive_eq_const
-- name    : GlobalTheory.UnifImmersive.eq_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:34.900002+00:00
-- url     : https://prove2.me/theorems/3fbde286-3c30-51c7-8cb6-148855779b15
-- title:
--   Unif Immersive: eq const
-- statement:
--   The Unif Immersive construction uses the eq const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LePreimageOfFst.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LePreimageOfFst.lean#L30-L43

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfFst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Points
open GlobalTheory GlobalTheory.UnifImmersive

theorem GlobalTheory.UnifImmersive.eq_const {X : Scheme.{0}} (t : Sp (DualNumber ℂ) ⟶ X) (o : Sp ℂ ⟶ X)
    (ho : spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ t = o)
    (H : ∀ (U : X.Opens) (f : Γ(X, U)), ⊤ ≤ o ⁻¹ᵁ U → TrivSqZeroExt.snd (valR t U f) = 0) :
    t = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ o := by sorry
