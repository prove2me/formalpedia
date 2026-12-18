-- Prove2me | solution 1 for GlobalTheory.ScalAA.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:33:38.757658+00:00
-- url     : https://prove2.me/submissions/91d03844-7308-46e1-99ba-59353b82770e

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteScalarBounds
import Theorems.hex_89.hex_5a.Thm_GlobalTheory_ScalAA_loss_sqrt_prod
import Theorems.hex_4e.hex_22.Thm_GlobalTheory_ScalAA_norm_sqrt_prod
import Theorems.hex_fa.hex_ab.Thm_GlobalTheory_ScalAA_sum_abs_count_AA_le
import Theorems.hex_fe.hex_8f.Thm_GlobalTheory_ScalAA_sAA_eq_prod
import Theorems.hex_a3.hex_98.Thm_GlobalTheory_ScalAA_log_discr_le
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3f.hex_f2.Thm_Formalism_L2_G_Cmp_CmpHypR_hyp
import Theorems.hex_f7.hex_b8.Thm_Formalism_L2_Ker_Nbr_count
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a7.hex_0a.Thm_GlobalTheory_DenSumPf_bigN_le
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_9b.hex_a5.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_m_le_bigN
import Theorems.hex_8b.hex_ee.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_sig_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.ScalAA
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.RowTest
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
set_option maxHeartbeats 1000000
namespace GlobalTheory.ScalAA
theorem _root_.solution {large₂ : SizeData₂ D} {F : Face D A} (s : HidaSetting large₂ R F) (ch : Choice R) (hF : ch.FieldOK) {C : ℝ} (hC : 2 ≤ C) :
    FinScalAt ch C large₂.sc.b ∧ InfScalAt ch C large₂.sc.b := by
  classical
  have hdisc := log_discr_le s
  obtain ⟨-, -, h4f, h44, -, hbig, -, -, -, -, -, -, -, hcc⟩ := s.size
  have hroot : ∀ w ∈ ch.S.PA, ∃ y : D.what₂.LL, D.what₂.embLL y = ((Real.sqrt (Ideal.absNorm w.asIdeal) : ℝ) : ℂ) :=
    fun w hw => hF.sqrt w (Or.inl hw)
  choose! r hr using hroot
  obtain ⟨n, hnb, hy⟩ := sAA_eq_prod ch.W ch.S.toGridChoice r hr
  have hq : ∀ w ∈ ch.S.PA, Ideal.absNorm w.asIdeal ≠ 0 := fun w _ h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hr2 : ∀ w ∈ ch.S.PA, r w ^ 2 = ((Ideal.absNorm w.asIdeal : ℕ) : D.what₂.LL) := fun w hw =>
    D.what₂.embLL.injective (by
      rw [map_pow, hr w hw, map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; rfl)
  set X : ℝ := ∑ w ∈ ch.S.PA, |(n w : ℝ)| * (Real.log (Ideal.absNorm w.asIdeal : ℕ) / 2) with hX
  have hL0 : 0 ≤ large₂.sc.L := Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _
  have hlogb : Real.log large₂.sc.b = large₂.sc.L := Real.log_exp _

  set M : ℝ := (D.R.m : ℝ) ^ 3 * (bigN D : ℝ) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hZ := sum_abs_count_AA_le D hcc ch.S.PA
  push_cast at hZ
  have hXle : X ≤ 8 * M * (D.R.f * large₂.sc.L / 50) := by
    have h1 : X ≤ ∑ w ∈ ch.S.PA, 8 * M * ((|(FractionalIdeal.count D.host.E w D.host.AA : ℝ)| +
        |(FractionalIdeal.count D.host.E w D.host.AAbar : ℝ)|) * Real.log (Ideal.absNorm w.asIdeal : ℕ)) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hl : 0 ≤ Real.log (Ideal.absNorm w.asIdeal : ℕ) / 2 := by
        have := Real.log_natCast_nonneg (Ideal.absNorm w.asIdeal); linarith
      have hn' := (Int.cast_le (R := ℝ)).2 (hnb w)
      push_cast at hn'
      calc |(n w : ℝ)| * (Real.log (Ideal.absNorm w.asIdeal : ℕ) / 2)
          ≤ 16 * ((D.R.m : ℝ) ^ 3 * (bigN D : ℝ) ^ 2 * (|(FractionalIdeal.count D.host.E w D.host.AA : ℝ)| +
            |(FractionalIdeal.count D.host.E w D.host.AAbar : ℝ)|)) * (Real.log (Ideal.absNorm w.asIdeal : ℕ) / 2) :=
            mul_le_mul_of_nonneg_right hn' hl
        _ = _ := by rw [hM]; ring
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hZ.trans hdisc) (by positivity))

  have hm44 : (44 : ℝ) ≤ D.R.m := by exact_mod_cast h44
  have hmf : (D.R.m : ℝ) ≤ D.R.f := by
    have : D.R.m ≤ D.R.f := le_trans (Nat.le_self_pow (by norm_num) _) h4f
    exact_mod_cast this
  have hd1 : (1 : ℝ) ≤ D.host.d := by exact_mod_cast (D.host.hyp.2.1 : Nat.Prime D.host.d).one_lt.le
  have hNle : (bigN D : ℝ) ≤ 8 * (D.R.N D.R.m : ℝ) ^ 2 := by exact_mod_cast GlobalTheory.DenSumPf.bigN_le D
  have hmN : (D.R.m : ℝ) ≤ bigN D := by exact_mod_cast ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.m_le_bigN (D := D)
  have hNR : (1 : ℝ) ≤ (D.R.N D.R.m : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (D.R.N D.R.m : ℝ) := by
      by_contra h
      have : (D.R.N D.R.m : ℝ) < 1 := not_le.1 h
      have : (D.R.N D.R.m : ℕ) = 0 := by
        have : (D.R.N D.R.m : ℕ) < 1 := by exact_mod_cast this
        omega
      rw [this] at hNle
      push_cast at hNle
      linarith
    nlinarith
  have hf0 : (0 : ℝ) ≤ D.R.f := by linarith
  have hmb : (D.R.m : ℝ) ≤ large₂.sc.b := by
    have h1 : (D.R.m : ℝ) ≤ D.R.m * D.R.f := le_mul_of_one_le_right (by linarith) (by linarith)
    have h2 : (D.R.m : ℝ) * D.R.f ≤ D.R.m * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hNR
    have h3 : (D.R.m : ℝ) * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 ≤ D.R.m * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * D.host.d :=
      le_mul_of_one_le_right (by positivity) hd1
    linarith
  have hm2N : (D.R.m : ℝ) ^ 2 * bigN D ≤ 8 * large₂.sc.b := by
    have h1 : (D.R.m : ℝ) ^ 2 * bigN D ≤ (D.R.m : ℝ) ^ 2 * (8 * (D.R.N D.R.m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hNle (by positivity)
    have h2 : (D.R.m : ℝ) ^ 2 * (8 * (D.R.N D.R.m : ℝ) ^ 2) ≤ 8 * ((D.R.m : ℝ) * D.R.f * (D.R.N D.R.m : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hmf (by positivity : (0 : ℝ) ≤ 8 * (D.R.m : ℝ) * (D.R.N D.R.m : ℝ) ^ 2)
      nlinarith
    have h3 : (D.R.m : ℝ) * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 ≤ D.R.m * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * D.host.d :=
      le_mul_of_one_le_right (by positivity) hd1
    linarith
  have hsig := ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.sig_nonneg ch.G
  have hb0 : 0 ≤ large₂.sc.b := by linarith
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨dl, h0, hfin, hsum, hv⟩ := loss_sqrt_prod ch.S.PA (fun w => Ideal.absNorm w.asIdeal) hq r hr2 n
    refine ⟨dl, ⟨h0, hfin, fun T => (hsum T).trans (hXle.trans ?_)⟩, fun w => ⟨_, hy, Or.inr (hv w)⟩⟩
    rw [bOne, hlogb]
    set P : ℝ := (D.R.m : ℝ) ^ 2 * (bigN D : ℝ) ^ 2 * D.R.f * large₂.sc.L with hP
    have hP0 : 0 ≤ P := by positivity
    have h1 : 8 * M * (D.R.f * large₂.sc.L / 50) = (4 / 25 * D.R.m) * P := by rw [hM, hP]; ring
    have h2 : (4 / 25 * (D.R.m : ℝ)) * P ≤ (C * large₂.sc.b) * P := mul_le_mul_of_nonneg_right (by nlinarith) hP0
    have h3 : (C * large₂.sc.b) * P ≤ D.R.m * (C * D.R.f * D.R.m * (bigN D : ℝ) ^ 2 * (large₂.sc.L + sig ch.G) * large₂.sc.b) := by
      have : (C * large₂.sc.b) * P = D.R.m * (C * D.R.f * D.R.m * (bigN D : ℝ) ^ 2 * large₂.sc.L * large₂.sc.b) := by rw [hP]; ring
      rw [this]
      have hc0 : 0 ≤ (D.R.m : ℝ) * (C * D.R.f * D.R.m * (bigN D : ℝ) ^ 2) * large₂.sc.b := by
        have : (0 : ℝ) ≤ C := by linarith
        positivity
      nlinarith
    linarith
  ·
    intro σ
    refine ⟨_, hy, (norm_sqrt_prod ch.S.PA (fun w => Ideal.absNorm w.asIdeal) hq r hr2 n σ).trans
      (Real.exp_le_exp.2 (hXle.trans ?_))⟩
    rw [aOne, hlogb]
    set Q : ℝ := (D.R.m : ℝ) * bigN D * D.R.f * large₂.sc.L with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have h1 : 8 * M * (D.R.f * large₂.sc.L / 50) = (4 / 25 * ((D.R.m : ℝ) ^ 2 * bigN D)) * Q := by rw [hM, hQ]; ring
    have h2 : (4 / 25 * ((D.R.m : ℝ) ^ 2 * bigN D)) * Q ≤ (C * large₂.sc.b) * Q := mul_le_mul_of_nonneg_right (by nlinarith) hQ0
    have h3 : (C * large₂.sc.b) * Q ≤ D.R.m * (C * D.R.f * bigN D * large₂.sc.b * large₂.sc.L + C * D.R.m * (bigN D : ℝ) ^ 2 * sig ch.G) := by
      have : (C * large₂.sc.b) * Q = D.R.m * (C * D.R.f * bigN D * large₂.sc.b * large₂.sc.L) := by rw [hQ]; ring
      rw [this]
      have : 0 ≤ (D.R.m : ℝ) * (C * D.R.m * (bigN D : ℝ) ^ 2 * sig ch.G) := by
        have : (0 : ℝ) ≤ C := by linarith
        positivity
      rw [mul_add]
      linarith
    linarith
end GlobalTheory.ScalAA
