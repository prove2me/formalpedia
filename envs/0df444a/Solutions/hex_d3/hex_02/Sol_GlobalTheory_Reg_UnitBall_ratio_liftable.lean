-- Prove2me | solution 1 for GlobalTheory.Reg.UnitBall.ratio_liftable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:31.886401+00:00
-- url     : https://prove2.me/submissions/af2f40e5-ca51-4836-8bf8-96eaa26d5fde

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
import Theorems.hex_e4.hex_9a.Thm_GlobalTheory_Reg_UnitBall_isUnit_of_ne
import Theorems.hex_37.hex_99.Thm_GlobalTheory_Reg_UnitBall_eFormL_isCst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_08.Thm_Formalism_L2_Pj_SecPt_lift_alg
import Theorems.hex_16.hex_a0.Thm_Formalism_L2_Pj_SecPt_lift_frac
import Theorems.hex_80.hex_51.Thm_Formalism_L2_Pj_evL_eFormL
import Theorems.hex_9f.hex_91.Thm_Formalism_L2_Pj_hdL_zero
import Theorems.hex_30.hex_e3.Thm_Formalism_L2_Pj_isUnit_of_lift_ne
import Theorems.hex_d7.hex_82.Thm_Formalism_L2_Pj_mem_RGL_of_stable
import Theorems.hex_ee.hex_12.Thm_Formalism_L2_Pj_nval_nonneg_iff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f4.hex_44.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_IsCst_of_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {y : PtsG G la → E.Pt' la} (hs : ∀ ζ, SecPt ζ (y ζ))
namespace GlobalTheory.Reg.UnitBall
theorem _root_.solution (hfd : FiniteDimensional (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w))
    (hU : IsUnif (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N)) [∀ ζ : PtsG G la, IsDVRAt ζ] (k : ℕ)
    (F F' : B.Cusp j (addL (wt0 D j) wL k)) (u : ∀ ζ, (hs ζ).T.Fr) (hu : ∀ ζ, valV (hs ζ).T.V (u ζ) ≤ 1)
    (h : ∀ ζ, (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc _ F')) ≠ 0 ∧
      (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc _ F)) = u ζ * (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc _ F'))) :
    ∃ c ∈ liftable hs hU, ∀ ζ, phiPt (hs ζ) c = u ζ := by
  let f := CurveLoc.fr0 (xplus X E hM) la G.N G.w k (X.inc _ F) (emb_mem_Vw (xplus X E hM) la G.N _ F)
  let d := CurveLoc.fr0 (xplus X E hM) la G.N G.w k (X.inc _ F') (emb_mem_Vw (xplus X E hM) la G.N _ F')
  have hf : ∀ ζ, (hs ζ).lift (f : Lw (xplus X E hM) la G.w) =
      (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc _ F)) * ((hs ζ).ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec (xplus X E hM) la G.w 0))⁻¹ ^ k := fun ζ => (hs ζ).lift_frac k _
  have hd : ∀ ζ, (hs ζ).lift (d : Lw (xplus X E hM) la G.w) =
      (hs ζ).ev (emb (xplus X E hM) la G.N (X.inc _ F')) * ((hs ζ).ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec (xplus X E hM) la G.w 0))⁻¹ ^ k := fun ζ => (hs ζ).lift_frac k _
  have hd0 : ∀ ζ, (hs ζ).lift (d : Lw (xplus X E hM) la G.w) ≠ 0 := fun ζ => by
    rw [hd]; exact mul_ne_zero (h ζ).1 (pow_ne_zero _ (inv_ne_zero (hs ζ).s0.ne_zero))
  obtain ⟨e, he⟩ := (isUnit_of_ne hs hfd hU (a := toOsK (xplus X E hM) la G.w d) hd0).exists_right_inv
  have hfe : toOsK (xplus X E hM) la G.w f = toOsK (xplus X E hM) la G.w d * (e * toOsK (xplus X E hM) la G.w f) := by rw [← mul_assoc, he, one_mul]
  have hval : ∀ ζ, phiPt (hs ζ) (e * toOsK (xplus X E hM) la G.w f) = u ζ := fun ζ => by
    have h1 := congrArg (phiPt (hs ζ)) hfe
    rw [map_mul (phiPt (hs ζ)) (toOsK (xplus X E hM) la G.w d), phiPt_to, phiPt_to] at h1
    refine mul_left_cancel₀ (hd0 ζ) ?_
    rw [← h1, hf, hd, (h ζ).2]; ring
  have hun : IsUnit (eFormL hs (X.inc _ F')) :=
    isUnit_of_lift_ne hs (x := algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) (emb (xplus X E hM) la G.N (X.inc _ F')))
      fun ζ => by rw [(hs ζ).lift_alg]; exact (h ζ).1
  obtain ⟨e', he'⟩ := hun.exists_right_inv
  have hr : eFormL hs (X.inc _ F') * (e' * eFormL hs (X.inc _ F)) = eFormL hs (X.inc _ F) := by
    rw [← mul_assoc, he', one_mul]
  have hc : Tay.IsCst (tayL hs) (e' * eFormL hs (X.inc _ F)) :=
    Tay.IsCst.of_mul (eFormL_isCst hs _) (by rw [hr]; exact eFormL_isCst hs _) hun
  refine ⟨e * toOsK (xplus X E hM) la G.w f, ⟨f, d, hd0, hfe, e' * eFormL hs (X.inc _ F), ?_, ?_⟩, hval⟩
  · refine mem_RGL_of_stable hs (S := {e' * eFormL hs (X.inc _ F), 0}) ?_ ?_ (Or.inl rfl)
    · rintro β s (rfl | rfl)
      · by_cases hβ : β = 0
        · rw [hβ, hdL_zero]; exact Or.inl rfl
        · exact Or.inr (hc.co hβ)
      · exact Or.inr (map_zero _)
    · rintro s (rfl | rfl)
      · intro ζ
        have h1 := congrArg (evL hs ζ) hr
        rw [map_mul (evL hs ζ) (eFormL hs _), evL_eFormL, evL_eFormL, (h ζ).2, mul_comm] at h1
        rw [mul_right_cancel₀ (h ζ).1 h1, nval_nonneg_iff]
        exact hu ζ
      · exact intAll_zero hs
  · show ιW hs (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) (emb (xplus X E hM) la G.N (X.inc _ F)) * w0inv (xplus X E hM) la G.w ^ k) =
      _ * ιW hs (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) (emb (xplus X E hM) la G.N (X.inc _ F')) * w0inv (xplus X E hM) la G.w ^ k)
    rw [map_mul, map_mul, ← mul_assoc]
    congr 1
    exact hr.symm.trans (mul_comm _ _)
end GlobalTheory.Reg.UnitBall
