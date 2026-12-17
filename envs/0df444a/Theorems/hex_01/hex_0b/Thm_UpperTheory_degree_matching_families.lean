-- Prove2me | Theorems.hex_01.hex_0b.Thm_UpperTheory_degree_matching_families
-- name    : UpperTheory.degree_matching_families
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:20:17.17764+00:00
-- url     : https://prove2.me/theorems/010b6ec7-37da-5c3b-b72c-49f2f2cfd87c
-- title:
--   Upper Theory: degree matching families
-- statement:
--   The Upper Theory construction uses the degree matching families property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/DegreeMatchingFamilies.lean#L96-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/DegreeMatchingFamilies.lean#L96-L201

import Mathlib
import Definitions.hex_05.hex_ea.Def_Development_AutomorphicArithmetic_DivisorFrames_FunctionFieldEssFiniteTypeInt
import Definitions.hex_76.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsComplexEmbeddingExtension
import Definitions.hex_23.hex_8a.Def_Development_AutomorphicArithmetic_DivisorFrames_EqGenericPointOfIntegralDim
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_2f.hex_bd.Def_Development_AutomorphicArithmetic_DivisorFrames_DegreeMatchingFamilies
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo

theorem UpperTheory.degree_matching_families :
    ∀ (k₀ : Type) [Field k₀] [NumberField k₀] (σ : k₀ →+* ℂ) (ι κ : Type) [Fintype ι] [DecidableEq κ] (X : ι → Scheme.{0}) (Y : κ → Scheme.{0}) [∀ a, IsIntegral (X a)] [∀ b, IsIntegral (Y b)] (sX : ∀ a, X a ⟶ Sp k₀) (sY : ∀ b, Y b ⟶ Sp k₀) [∀ a, LocallyOfFiniteType (sX a)] [∀ b, LocallyOfFiniteType (sY b)] (d n : ℕ) (P : ∀ a, Set (X a)) (Q : ∀ b, Set (Y b)) (M : ∀ (k : Type) [Field k] (a : ι) (b : κ), (Sp k ⟶ X a) → (Sp k ⟶ Y b) → Prop), (∀ a, topologicalKrullDim (X a) = d) → (∀ b, topologicalKrullDim (Y b) = d) → 0 < n → (∀ a, genericPoint (X a) ∈ P a) → (∀ b, genericPoint (Y b) ∈ Q b) → (∀ (k : Type) [Field k] a b w q, M k a b w q → w ≫ sX a = q ≫ sY b ∧ w (closedPoint k) ∈ P a ∧ q (closedPoint k) ∈ Q b) → (∀ (k : Type) [Field k] a (w : Sp k ⟶ X a), w (closedPoint k) ∈ P a → ∃ b q, M k a b w q) → (∀ (k : Type) [Field k] a b b' w q q', M k a b w q → M k a b' w q' → (⟨b, q⟩ : Σ b, (Sp k ⟶ Y b)) = ⟨b', q'⟩) → (∀ (k k' : Type) [Field k] [Field k'] (ψ : k →+* k') a b w q, M k a b w q → M k' a b (spMap ψ ≫ w) (spMap ψ ≫ q)) → (∀ b (q : Sp ℂ ⟶ Y b), q ≫ sY b = spMap σ → q (closedPoint ℂ) ∈ Q b → Nat.card {w : Σ a, (Sp ℂ ⟶ X a) // M ℂ w.1 b w.2 q} = n) → ∃ (b : ι → κ) (θ : ∀ a, (Y (b a)).functionField →+* (X a).functionField), (∀ a, M _ a (b a) (gpt (X a)) (spMap (θ a) ≫ gpt (Y (b a)))) ∧ (∀ a, 0 < embDeg (θ a)) ∧ ∀ b₀, ∑ a ∈ Finset.univ.filter (fun a => b a = b₀), embDeg (θ a) = n := by sorry
