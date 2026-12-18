-- Prove2me | Theorems.hex_13.hex_6e.Thm_UpperTheory_Cb_exists_chart_lift_of_finite_cover
-- name    : UpperTheory.Cb.exists_chart_lift_of_finite_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:36:00.520482+00:00
-- url     : https://prove2.me/theorems/136e7ddc-1811-5f66-89bd-544b9591955e
-- title:
--   Cb: exists chart lift of finite cover
-- statement:
--   The Cb construction uses the exists chart lift of finite cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsChartLiftOfFiniteCover.lean#L199-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsChartLiftOfFiniteCover.lean#L199-L223

import Mathlib
import Definitions.hex_b0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Edge1
import Definitions.hex_0b.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PActsLin
import Definitions.hex_76.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ChineseRemainderFiniteCover
import Definitions.hex_af.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulActionInclusion
import Definitions.hex_67.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PColQEx
import Definitions.hex_ba.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_SmRangeCongr
import Definitions.hex_bf.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeSignEmb
import Definitions.hex_33.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDtBasic
import Definitions.hex_89.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDtPull
import Definitions.hex_9c.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PDualForm
import Definitions.hex_a7.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeB
import Definitions.hex_1e.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeInj
import Definitions.hex_8e.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeRel
import Definitions.hex_01.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceEqZeroOfBot
import Definitions.hex_43.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PFieldLe
import Definitions.hex_95.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PFixLoc
import Definitions.hex_f4.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FixZOf
import Definitions.hex_00.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FiltrationBoundaryCriterionOfWdBasic
import Definitions.hex_33.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FiltrationCocycleLiftCriterionOfWdBasic
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PullbackKahlerOmegaBounded
import Definitions.hex_84.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PGoodZ
import Definitions.hex_3f.hex_77.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdApply
import Definitions.hex_41.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RatioMemRB
import Definitions.hex_f2.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IdJCriterion
import Definitions.hex_ae.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PIdVal
import Definitions.hex_87.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_EuclideanHeightMul
import Definitions.hex_dd.hex_de.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulExactWeaklyRegular
import Definitions.hex_b7.hex_10.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulTwoExactOfGl2
import Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulTwoInjectiveOfGl1
import Definitions.hex_76.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WeightInverseContinuity
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KSubOf
import Definitions.hex_d8.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKapInd
import Definitions.hex_12.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TmulMemTensorRing
import Definitions.hex_93.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKunDec
import Definitions.hex_c2.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PoincareLelong
import Definitions.hex_44.hex_da.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProjectiveLineTwo
import Definitions.hex_ca.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLCupRel
import Definitions.hex_60.hex_34.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ExistsPt
import Definitions.hex_0c.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MemOmAIff
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLatOm
import Definitions.hex_f3.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MapUnitEq
import Definitions.hex_2f.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocEq
import Definitions.hex_d8.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocForms
import Definitions.hex_32.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocMax
import Definitions.hex_d0.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocOne
import Definitions.hex_0b.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocReg
import Definitions.hex_b4.hex_91.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdUniImpliesMJ
import Definitions.hex_5f.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PMinorSum
import Definitions.hex_ca.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PMuSpan
import Definitions.hex_4b.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_POmLoc
import Definitions.hex_4f.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeDifferentialIdentityApply
import Definitions.hex_e6.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProductCupOfSystem
import Definitions.hex_97.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdOneApply
import Definitions.hex_1a.hex_be.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPLift
import Definitions.hex_67.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPTheta
import Definitions.hex_39.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PrBOf
import Definitions.hex_92.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IntegralClosureMonoSubset
import Definitions.hex_a9.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ValuationMulBis
import Definitions.hex_7c.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RCupOf
import Definitions.hex_39.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRCupTop
import Definitions.hex_e1.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_UnscUnscInv
import Definitions.hex_27.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRestrictionTraceDegreeOne
import Definitions.hex_ea.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRYBasic
import Definitions.hex_31.hex_41.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IntegralClosureFiniteGenerated
import Definitions.hex_f2.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceMemRB
import Definitions.hex_96.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRegulatorTrivialCase
import Definitions.hex_66.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRegLat
import Definitions.hex_0a.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PResVal
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRowEx
import Definitions.hex_b3.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSubQEx
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSysBasic
import Definitions.hex_c7.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CoordinateSystemDegreeOneOfUniversalDerivation
import Definitions.hex_eb.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CoordinateSystemDegreeTwoOfUniversalDerivation
import Definitions.hex_69.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSysOk
import Definitions.hex_bc.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RowMuNull
import Definitions.hex_fe.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PThMuLat
import Definitions.hex_84.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MemUniInr
import Definitions.hex_a7.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrLin
import Definitions.hex_1f.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrTop
import Definitions.hex_19.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PTrVal
import Definitions.hex_01.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PValBasic
import Definitions.hex_d1.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PullbackKahlerDegree
import Definitions.hex_64.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdBasic
import Definitions.hex_1e.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdUni
import Definitions.hex_13.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_YbValTensor
import Definitions.hex_91.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCmpG
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCmpT
import Definitions.hex_75.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYCols
import Definitions.hex_00.hex_87.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ExistsInv
import Definitions.hex_ec.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYMain
import Definitions.hex_46.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeltaConst
import Definitions.hex_0e.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ZActionCriterion
import Definitions.hex_42.hex_0a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MinorsCocycle
import Definitions.hex_0c.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ImgTransInlE
import Definitions.hex_bf.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PowMulMem
import Definitions.hex_7c.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CechZero
import Definitions.hex_96.hex_39.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsChartLiftOfFiniteCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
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
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct

theorem UpperTheory.Cb.exists_chart_lift_of_finite_cover :
    ∀ (d a : ℕ) (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K] [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K'] (x : Fin (d + 1) → F) (j2 : K →ₐ[ℂ] K'),
      IsFinCover ℂ K x → IsFinCover ℂ K' x →
      (∀ (i : Fin (d + 1)) (e : rB ℂ K' x {i} →ₐ[ℂ] ℂ), ∃ j : Fin (d + 1), ∀ v ∈ R2 x j2 {j}, ∃ (b : K') (hb : b ∈ rB ℂ K' x {i}), e ⟨b, hb⟩ ≠ 0 ∧ b * v ∈ rB ℂ K' x {i}) →
      IsReduced ((rB ℂ K' x {0}) ⧸ (Ideal.span (Set.range fun j : Fin d => (⟨_, tco_mem ℂ K' x j⟩ : rB ℂ K' x {0})))) →
      (∀ (i : Fin (d + 1)), i ≠ 0 → ∀ e : rB ℂ K' x {i} →ₐ[ℂ] ℂ, ¬ IsFix (rB ℂ K' x {i}) e j2 (rB ℂ K x {i})) →
      (∀ e : rB ℂ K' x {0} →ₐ[ℂ] ℂ, IsFix (rB ℂ K' x {0}) e j2 (rB ℂ K x {0}) → ∀ j : Fin d, e ⟨_, tco_mem ℂ K' x j⟩ = 0) →
      ∀ (Fx : Finset (fib ℂ K' x)), (∀ e : fib ℂ K' x, e ∈ Fx ↔ IsFix (rB ℂ K' x {0}) e.1 j2 (rB ℂ K x {0})) →
      (∀ e ∈ Fx, ∀ (b : K) (hb1 : algebraMap K K' b ∈ rB ℂ K' x {0}), b ∈ rB ℂ K x {0} → e.1 ⟨_, hb1⟩ = 0 →
        ∃ (c : K) (hc1 : algebraMap K K' c ∈ rB ℂ K' x {0}), c ∈ rB ℂ K x {0} ∧ e.1 ⟨_, hc1⟩ ≠ 0 ∧
          ∃ g : Fin d → K, (∀ l, g l ∈ rB ℂ K x {0}) ∧ c * b = ∑ l, g l * algebraMap F K (x l.succ / x 0)) →
      ∀ A : fib ℂ K' x → Matrix (Fin d) (Fin d) ℂ,
      (∀ e ∈ Fx, ∀ m : Fin d, ∃ (c : K') (hc : c ∈ rB ℂ K' x {0}) (g : Fin d → K') (hg : ∀ l, g l ∈ rB ℂ K' x {0}), e.1 ⟨c, hc⟩ ≠ 0 ∧
        c * j2 (algebraMap F K (x m.succ / x 0)) = ∑ l, g l * algebraMap F K' (x l.succ / x 0) ∧ ∀ l, e.1 ⟨g l, hg l⟩ = e.1 ⟨c, hc⟩ * A e m l) →
      (∀ e ∈ Fx, (1 - A e).det ≠ 0) →
      ∀ u : ∀ p : ℕ, (cech fun I => omB ℂ K (rB ℂ K x I) a).H p →ₗ[ℂ] (cech fun I => omB ℂ K (rB ℂ K x I) a).H p,
      (∀ (p : ℕ) (b : Finset (Fin (d + 1)) → DR ℂ K) (hb : b ∈ (cech fun I => omB ℂ K (rB ℂ K x I) a).Z p),
        ∃ bt ∈ (cech fun s : Finset (Fin (d + 1) ⊕ₗ Fin (d + 1)) => omB ℂ K' (RY x j2 (lft s) (rgt s)) a).Z p,
          (∀ J, bt (uni ∅ J) = pr2L j2 (b J)) ∧
          ∃ h : trC (k := ℂ) (K := K) (L := K') (fun I => bt (uni I ∅)) ∈ (cech fun I => omB ℂ K (rB ℂ K x I) a).Z p,
            u p (Submodule.Quotient.mk ⟨b, hb⟩) = Submodule.Quotient.mk ⟨_, h⟩) →
      (∀ p : ℕ, FiniteDimensional ℂ ((cech fun I => omB ℂ K (rB ℂ K x I) a).H p)) →
      ∑ p ∈ Finset.range (d + 1), (-1 : ℂ) ^ p * LinearMap.trace ℂ _ (u p) =
        ∑ e ∈ Fx, (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • (A e).map Polynomial.C)).coeff a / (1 - A e).det := by sorry
