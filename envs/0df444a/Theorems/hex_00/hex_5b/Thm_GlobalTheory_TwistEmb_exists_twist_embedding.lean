-- Prove2me | Theorems.hex_00.hex_5b.Thm_GlobalTheory_TwistEmb_exists_twist_embedding
-- name    : GlobalTheory.TwistEmb.exists_twist_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:43:04.991524+00:00
-- url     : https://prove2.me/theorems/005b4afa-6c9c-5ab2-8076-5ca5d2d5b39a
-- title:
--   Twist Emb: exists twist embedding
-- statement:
--   The Twist Emb construction uses the exists twist embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CocycleTrivialOnProjectiveCover.lean#L338-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CocycleTrivialOnProjectiveCover.lean#L338-L424

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CocycleTrivialOnProjectiveCover
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open GlobalTheory.Points GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TwistEmb

theorem GlobalTheory.TwistEmb.exists_twist_embedding : ∀ (O : Type) [CommRing O] (X : Scheme.{0}) [IsReduced X] (s : X ⟶ Sp O) (J : Type) (U : J → X.Opens) (n : J → ℕ) (G : ∀ j j', Matrix (Fin (n j)) (Fin (n j')) Γ(X, U j ⊓ U j')), IsProjOver s → (∀ x : X, ∃ j, x ∈ U j) → (∀ (k : Type) [Field k] (w : Sp k ⟶ X) j, ⊤ ≤ w ⁻¹ᵁ U j → (G j j).map (valF w _) = 1) → (∀ (k : Type) [Field k] (w : Sp k ⟶ X) j j' j'', ⊤ ≤ w ⁻¹ᵁ U j → ⊤ ≤ w ⁻¹ᵁ U j' → ⊤ ≤ w ⁻¹ᵁ U j'' → (G j j').map (valF w _) * (G j' j'').map (valF w _) = (G j j'').map (valF w _)) → ∃ (L : FinLB X) (M : ℕ) (σ : Fin L.n → J) (A : ∀ i, Matrix (Fin (M + 1)) (Fin (n (σ i))) Γ(X, L.U i)) (B : ∀ i, Matrix (Fin (n (σ i))) (Fin (M + 1)) Γ(X, L.U i)), (∀ i, IsAffineOpen (L.U i)) ∧ (∀ i, L.U i ≤ U (σ i)) ∧ (∀ i, B i * A i = 1) ∧ ∀ (k : Type) [Field k] (w : Sp k ⟶ X) i i', ⊤ ≤ w ⁻¹ᵁ L.U i → ⊤ ≤ w ⁻¹ᵁ L.U i' → (A i).map (valF w _) = valF w _ (L.g i i').val • ((A i').map (valF w _) * (G (σ i') (σ i)).map (valF w _)) := by sorry
