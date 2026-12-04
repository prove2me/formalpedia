-- Prove2me | solution 1 for GlobalTheory.SiegelNearby.exists_nhds_sameComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:18:22.98456+00:00
-- url     : https://prove2.me/submissions/79055262-a8c8-4264-b2b9-b4091ad204d5

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtaleStatement
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyComplexPointEqOfSamePeriodMatrixStatement
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLocalPeriodMatrix
import Definitions.hex_57.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSeparatingPairs
import Definitions.hex_28.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SameCompOfIsHolTo
import Definitions.hex_4e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNhdsSubsetImage
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_b7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicChart
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Theorems.hex_18.hex_8a.Thm_GlobalTheory_SiegelNearby_exists_section_pull
import Theorems.hex_45.hex_18.Thm_GlobalTheory_SiegelNearby_exists_sqOf_polPB
import Theorems.hex_2a.hex_6d.Thm_GlobalTheory_SiegelNearby_exists_etale_sqrt
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_51.hex_aa.Thm_GlobalTheory_EtaleLocInj_exists_open_injOn
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_cf.hex_c3.Thm_GlobalTheory_HolChart_exists_holomorphic_chart
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_KeyFam_sameComp_of_isHolTo
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_KeyFam_sqOf_calculus
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_LocLift_isHolTo_comp_hom
import Theorems.hex_1e.hex_08.Thm_GlobalTheory_LocLift_isHolTo_mono
import Theorems.hex_95.hex_f3.Thm_GlobalTheory_PeriodLift_exists_local_period_matrix
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_RelExp_isHolTo_mono
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_fa.hex_e7.Thm_GlobalTheory_SiegelOpen_exists_nhds_subset_image
import Theorems.hex_9b.hex_39.Thm_GlobalTheory_SubfieldChart_exists_holomorphic_chart
import Theorems.hex_30.hex_b9.Thm_GlobalTheory_T_siegelFamily_complexPoint_eq_of_same_periodMatrix
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SiegelNearby
open GlobalTheory.ZM.SiegPull GlobalTheory.RigidTranslate
variable {h k : ℕ} {o : Type} [CommRing o] {ζ : o} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.SiegelNearby
theorem _root_.solution : Out.Laws → Out.Laws2 → ThetaUnifAV → ∀ (h k : ℕ) (K : Type) [Field K] (ζ : K) (σ : K →+* ℂ) (F : SFam h k ζ), 1 ≤ h → 3 ≤ k → Odd k → σ ζ = Complex.exp (-(2 * Real.pi * Complex.I) / k) → ∀ (τ₀ : Matrix (Fin h) (Fin h) ℂ) (p₀ : Sp ℂ ⟶ F.X), p₀ ≫ F.s = spMap σ → PtAt F.univ p₀ τ₀ → ∃ N ∈ nhds τ₀, ∀ τ ∈ N, ∀ p : Sp ℂ ⟶ F.X, p ≫ F.s = spMap σ → PtAt F.univ p τ → SameComp F.s σ p p₀ := by
  intro hL _ hU h k K _ ζ σ F hh hk ho hζ τ₀ p₀ hs ⟨P₀, lev₀, φ₀, hper, hsq, hlev⟩
  have hζ' : IsUnit ζ := IsUnit.mk0 _ fun e => Complex.exp_ne_zero _ (by rw [← hζ, e, map_zero])
  obtain ⟨R, _, π, p₁, Q₁, φ₁, het, rfl, hQ₁, hT⟩ := exists_etale_sqrt hL σ F (by omega) hζ' p₀
  obtain ⟨Q, φ, ψ, hQ, hpb, rfl⟩ := exists_sqOf_polPB hL hQ₁ hT p₁ hsq
  choose l hl hl' using fun a => exists_section_pull hQ.1 (F.univ.lev a) k (F.univ.lev_tors a)
  have := F.smooth
  have sm : SmoothOfRelativeDimension (h * (h + 1) / 2) (π ≫ F.s) := by
    have := smoothOfRelativeDimension_comp 0 (h * (h + 1) / 2) π F.s
    rwa [zero_add] at this
  have : Smooth (π ≫ F.s) := SmoothOfRelativeDimension.smooth (h * (h + 1) / 2) _
  obtain ⟨B, y, -, -, -, -, hB, hB0, hy0, hys, hyh, hyi, -⟩ :=
    SubfieldChart.exists_holomorphic_chart K σ _ (π ≫ F.s) _ p₁ sm (by rw [← Category.assoc, hs])
  subst hy0
  obtain ⟨B₁, τ, hB₁, hB₁0, hB₁B, hτ0, hτd, hτ⟩ := PeriodLift.exists_local_period_matrix hL hU K σ _ (π ≫ F.s) Q h k _ l
    B y 0 P₀ ψ τ₀ lev₀ inferInstance (by omega) hl hB hB0 hys hyh hpb hper fun a => by
      apply hQ.1.1.hom_ext
      · rw [Category.assoc, hlev, Category.assoc, Category.assoc, hl']
      · rw [Category.assoc, hpb.1.1.w, ← Category.assoc, Over.w, Category.assoc, Over.w]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hpt : ∀ b ∈ B₁, PtAt F.univ (y b ≫ π) (τ b) := fun b hb => by
    obtain ⟨P, χ, lev, h₁, h₂, h₃⟩ := hτ b hb
    exact ⟨P, lev, χ ≫ φ, h₂, (sqOf_calculus h k K ζ _ _ _ F.s F.univ π).1 _ Q P φ χ hQ h₁, fun a => by
      rw [← Category.assoc, h₃, Category.assoc, hl', Category.assoc]⟩
  have hys' : ∀ b ∈ B, (y b ≫ π) ≫ F.s = spMap σ := fun b hb => by rw [Category.assoc, hys b hb]
  obtain ⟨B₂, hB₂, hB₂0, hB₂B, hinj⟩ := EtaleLocInj.exists_open_injOn _ _ π _ B y 0 het hB hB0 hyh
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hB₁.inter hB₂) 0 ⟨hB₁0, hB₂0⟩
  have hbB : Metric.ball 0 ε ⊆ B := fun b hb => hB₁B (hball hb).1
  obtain ⟨N, hN, hNτ⟩ := SiegelOpen.exists_nhds_subset_image h (Metric.ball 0 ε) τ 0 Metric.isOpen_ball
    (Metric.mem_ball_self hε) (fun i j => (hτd i j).mono fun b hb => (hball hb).1)
    (fun b hb => let ⟨_, _, _, H, _⟩ := hpt b (hball hb).1; ⟨H.2.1, H.2.2.1⟩) fun b hb b' hb' e =>
      hyi (hbB hb) (hbB hb') (hinj b (hball hb).2 b' (hball hb').2
        (GlobalTheory.T.siegelFamily_complexPoint_eq_of_same_periodMatrix hL hU h k K ζ σ F hh hk ho hζ (τ b) _ _ (hys' b (hbB hb)) (hys' b' (hbB hb'))
          (hpt b (hball hb).1) (e ▸ hpt b' (hball hb').1)))
  refine ⟨N, hτ0 ▸ hN, fun t ht p hp hpt' => ?_⟩
  have H := hpt'
  obtain ⟨_, _, _, H, _⟩ := H
  obtain ⟨b, hb, rfl⟩ := hNτ t ht H.2.1 H.2.2.1
  rw [GlobalTheory.T.siegelFamily_complexPoint_eq_of_same_periodMatrix hL hU h k K ζ σ F hh hk ho hζ (τ b) p _ hp (hys' b (hbB hb)) hpt' (hpt b (hball hb).1)]
  exact sameComp_of_isHolTo K σ _ F.s _ (Metric.ball 0 ε) (fun b => y b ≫ π) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun b hb => hys' b (hbB hb))
    (LocLift.isHolTo_comp_hom (LocLift.isHolTo_mono hyh Metric.isOpen_ball hbB) π) b hb 0 (Metric.mem_ball_self hε)
end GlobalTheory.SiegelNearby
