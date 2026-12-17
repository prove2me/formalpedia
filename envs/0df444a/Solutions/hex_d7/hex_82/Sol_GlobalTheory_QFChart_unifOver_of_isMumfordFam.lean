-- Prove2me | solution 1 for GlobalTheory.QFChart.unifOver_of_isMumfordFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:08:05.767481+00:00
-- url     : https://prove2.me/submissions/aba6172d-3453-4fe5-ae1c-857849427cf9

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensOfDataFrom
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiFiniteTautologicalChartOfSeparation
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_99.hex_9e.Thm_GlobalTheory_PolDeg_IsMumfordFam_isCN
import Theorems.hex_f0.hex_2c.Thm_GlobalTheory_PolDeg_IsMumfordFam_unif
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_PolDeg_IsMumfordOf_isCN
import Theorems.hex_58.hex_86.Thm_GlobalTheory_PolDeg_IsMumfordOf_unif
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_isSemiAbelian_of_grpIso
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
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.QFChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ}
namespace GlobalTheory.QFChart
theorem _root_.solution {F : SFam g n ζ} {S : Scheme.{0}} {j : F.X ⟶ S} {V : Type} [CommRing V] [IsDomain V]
    [IsLocalRing V] {ξ : Sp V ⟶ S} {Q : Data V} {G₁ : Over (Sp V)} [GrpObj G₁] {y : Sp (FractionRing V) ⟶ F.X}
    {α₁ : pullback G₁.hom (jK V) ⟶ F.univ.A.left} (hG : IsSemiAbelian G₁) (hy : y ≫ j = jK V ≫ ξ)
    (h : IsMumfordFam F y α₁ Q) : UnifOver F j ξ Q := by
  refine ⟨h.isCN, fun R' _ _ _ ρ hR hρ hf D ε hD => ?_⟩
  obtain ⟨G', _, _, π, A, U, hπ, κ, πK, α, α₂, hκ, -, hA, hsq, hL, -⟩ := h.unif R' ρ hR hρ hf D ε hD
  obtain ⟨E, hE, -⟩ := grpPullback_iso hπ (isGrpPullback_pullback G₁ (spMap ρ))
  exact ⟨G', inferInstance, inferInstance, A, U, κ ≫ y, α, α₂,
    isSemiAbelian_of_grpIso E (IsSemiAbelian.pullback _ G₁ hG),
    by rw [Category.assoc, hy, ← Category.assoc, hκ, Category.assoc], hA, hsq, hL⟩
end GlobalTheory.QFChart
