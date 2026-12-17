-- Prove2me | Theorems.hex_26.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_HtPull_deriv_gen
-- name    : GlobalTheory.CompanionTheory.Ar.HtPull.deriv_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:27.528405+00:00
-- url     : https://prove2.me/theorems/2685b74f-9388-5377-ad12-1c258db99e70
-- title:
--   Ht Pull: deriv gen
-- statement:
--   The Ht Pull construction uses the deriv gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateWeilPullback.lean#L24-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateWeilPullback.lean#L24-L67

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_c3.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilUniqueStatement
import Definitions.hex_f7.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilLocalStatement
import Definitions.hex_9e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapSnd
import Definitions.hex_43.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionPullbackPointsStatement
import Definitions.hex_9d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingTransportRelationStatement
import Definitions.hex_71.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiAbelianOfPullbackStatement
import Definitions.hex_a0.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberSectionDerivationStatement
import Definitions.hex_b7.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackSmoothStatement
import Definitions.hex_c4.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackStatement
import Definitions.hex_4b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullback
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtPull

theorem GlobalTheory.CompanionTheory.Ar.HtPull.deriv_gen {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
    {E : Type} [AddCommGroup E] [Module Ω E] {M : LieModel G ξ E} {A : Type} [CommRing A] {g : A →+* Ω}
    (hg : Function.Injective g) {x : Spec (CommRingCat.of A) ⟶ X} (hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ)
    {W : G.left.Opens} (s : Γ(G.left, W)) (hin : ∀ v : epsAt x ⟶ G, IsTanAt G x v → ⊤ ≤ v.left ⁻¹ᵁ W)
    {r : ℕ} {B : Fin r → E} {v : Fin r → (epsAt x ⟶ G)}
    (hl : ∀ e u, LiePull.Ext g x M e u → e ∈ Submodule.span g.range (Set.range B))
    (hv : ∀ k, LiePull.Ext g x M (B k) (v k)) (hk : ∀ k, ⊤ ≤ (v k).left ⁻¹ᵁ W) {e : E} {u : epsAt x ⟶ G}
    (h : ⊤ ≤ u.left ⁻¹ᵁ W) (hu : LiePull.Ext g x M e u) :
    ∃ a : Fin r → A, e = ∑ k, g (a k) • B k ∧
      (secVal (B := DualNumber A) u.left W h s).snd = ∑ k, a k * (secVal (B := DualNumber A) (v k).left W (hk k) s).snd := by sorry
