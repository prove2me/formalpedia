-- Prove2me | Theorems.hex_08.hex_28.Thm_SheetDecomposition_One_const_chart
-- name    : SheetDecomposition.One.const_chart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:18:42.649649+00:00
-- url     : https://prove2.me/theorems/0828be8f-4120-5c4a-995f-5c824f3b609e
-- title:
--   One: const chart
-- statement:
--   The One construction uses the const chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/OnePieceB.lean#L36-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/OnePieceB.lean#L36-L81

import Definitions.hex_ed.hex_3c.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceA
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_5b.hex_1e.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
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
noncomputable section
open SheetDecomposition SheetDecomposition.One
open AlgebraicGeometry CategoryTheory Filter Topology Metric TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem SheetDecomposition.One.const_chart {K : Type} [Field K] (σ : K →+* ℂ) {X : Scheme.{0}} (s : X ⟶ Sp K) {Ω : Type} [Field Ω] [Algebra K Ω]
    (ξ : Sp Ω ⟶ X) (V : X.Opens) (hV : IsAffineOpen V) (F : (Sp ℂ ⟶ X) → ℂ) (d : ℕ) (hs : SmoothOfRelativeDimension d s)
    (hξs : ξ ≫ s = spMap (algebraMap K Ω)) (hξ : IsCptGen ξ) (hcl : ConstClosed K Ω) (hVc : ∀ q ∈ V, genPt ξ ⤳ q)
    (hF : ∀ (m : ℕ) (T : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ X)), IsOpen T → IsPreconnected T → IsHolTo T y →
      (∀ b ∈ T, ⊤ ≤ y b ⁻¹ᵁ V) → ∀ b ∈ T, ∀ b' ∈ T, F (y b) = F (y b'))
    (x x' : Sp ℂ ⟶ X) (hx : x ≫ s = spMap σ) (hx' : x' ≫ s = spMap σ) (hxV : ⊤ ≤ x ⁻¹ᵁ V) (hxV' : ⊤ ≤ x' ⁻¹ᵁ V) :
    F x = F x' := by sorry
