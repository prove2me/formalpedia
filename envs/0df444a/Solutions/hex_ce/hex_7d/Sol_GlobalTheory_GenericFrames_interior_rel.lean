-- Prove2me | solution 1 for GlobalTheory.GenericFrames.interior_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:01.607233+00:00
-- url     : https://prove2.me/submissions/04759e49-0bad-4276-bfb0-854fd784b33d

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodMulVec
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlasStatement
import Definitions.hex_f7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsComponentOfModelChartsStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableHolomorphicFamiliesSmoothStatement
import Definitions.hex_3c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendstoStatement
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e8.hex_12.Thm_GlobalTheory_T_period_coordinates_frames_lift_tendsto
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.GenericFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
variable {g m : ℕ} (idx : Fin g ≃ X.Ψ × Fin r) {La : Type} (φ : La → Fin r → E) (T : Fin g → Fin g → Prop)
variable {B : Set (Fin m → ℂ)} (hB : IsOpen B) (P : (Fin m → ℂ) → La → Fin g → ℂ)
  (hP : ∀ a, ContinuousOn (fun b => P b a) B) (f : (Fin m → ℂ) → ℂ)
include hB hP
namespace GlobalTheory.GenericFrames
theorem _root_.solution (hφ : ∀ v ∈ X.Λ, ∃ a, φ a = v) (hne : ∀ b ∈ B, ∃ᶠ b' in 𝓝 b, f b' ≠ 0)
    (honto : ∀ x₀ ∈ X.dom, ∀ b₀ ∈ B, ∀ h, Rel X idx φ T x₀ (P b₀) h → ∀ b ∈ B, ∃ x ∈ X.dom, Rel X idx φ T x (P b) h)
    (hmono : ∀ x ∈ X.dom, ∀ b ∈ B, ∀ b' ∈ B, ∀ h h', Rel X idx φ T x (P b) h → Rel X idx φ T x (P b') h' →
      f b = f b') :
    interior {x | x ∈ X.dom ∧ ∃ b ∈ B, f b = 0 ∧ ∃ h, Rel X idx φ T x (P b) h} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x₀ hx₀ => ?_
  have hV := mem_interior_iff_mem_nhds.1 hx₀
  obtain ⟨hx₀d, b₀, hb₀, -, h, hh⟩ := interior_subset hx₀
  choose! x₁ hx₁ hr₁ using honto x₀ hx₀d b₀ hb₀ h hh
  have hBn : ∀ᶠ b in 𝓝 b₀, b ∈ B := hB.mem_nhds hb₀
  have key := GlobalTheory.T.period_coordinates_frames_lift_tendsto E r X _ (𝓝 b₀) x₀ x₁ hx₀d (hBn.mono hx₁) (fun v hv τ i => by
    obtain ⟨a, rfl⟩ := hφ v hv
    obtain ⟨j, hj⟩ := idx.surjective (τ, i)
    obtain ⟨rfl, rfl⟩ : τ = (idx j).1 ∧ i = (idx j).2 := by rw [hj]; exact ⟨rfl, rfl⟩
    change Tendsto (fun b => pc X (x₁ b) (φ a) _ _) _ (𝓝 (pc X x₀ (φ a) _ _))
    rw [hh.2]
    have hc : ContinuousAt (fun b => (h *ᵥ P b a) j) b₀ := by
      have h1 : Continuous fun w : Fin g → ℂ => (h *ᵥ w) j :=
        (continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id)
      exact h1.continuousAt.comp ((hP a).continuousAt hBn)
    exact hc.tendsto.congr' (hBn.mono fun b hb => ((hr₁ b hb).2 a j).symm)) _ hV
  obtain ⟨b, hb0, hb, x, ⟨hx, b', hb', h0, h', hh'⟩, hxx⟩ := ((hne b₀ hb₀).and_eventually (hBn.and key)).exists
  refine hb0 ((hmono x hx b hb b' hb' h h' ⟨hh.1, fun a j => ?_⟩ hh').trans h0)
  exact (hxx _ _ _).trans ((hr₁ b hb).2 a j)
end GlobalTheory.GenericFrames
