-- Prove2me | solution 1 for GlobalTheory.SectionProduct.tie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:47:07.717471+00:00
-- url     : https://prove2.me/submissions/7461ce67-755e-4859-aa42-eb629d6cb8ad

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BirationalOfFormRatiosFullTrdegStatement
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveLocOfCountQAt
import Definitions.hex_a6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimesStatement
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPointsStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FractionToIntegralSectionSmulEq
import Theorems.hex_ad.hex_d5.Thm_GlobalTheory_SectionProduct_exists_equiv_pi
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_SectionProduct_fractionToIntegralSection_smul_eq
import Theorems.hex_a4.hex_86.Thm_GlobalTheory_SectionProduct_ratio_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6b.hex_c5.Thm_Formalism_L2_Pj_CurveModel_fractionToIntegralSection_smul_eq
import Theorems.hex_6a.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toOsK_eq_zero_iff
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_25.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_ratio_eq
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_65.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_T0_ValuationResidueLemmas_ratio_eq
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
open GlobalTheory GlobalTheory.SectionProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.SectionProduct
theorem _root_.solution {ι : Type} [Finite ι] (Ω : ι → Type) [∀ Z, CommRing (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)]
    (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z) (g0 : B.Cusp j wF)
    (hinj : ∀ f : ↥(Frac0 X la G.w), (∀ Z, phiZ X la G.N (Ω Z) (gF Z) G.w f = 0) → f = 0)
    (hone : ∀ Q : Ideal ↥(Frac0 X la G.w), Q.IsPrime → Jid X la G.w ≤ Q → ∀ Z Z',
      RingHom.ker (phiZ X la G.N (Ω Z) (gF Z) G.w) ≤ Q → RingHom.ker (phiZ X la G.N (Ω Z') (gF Z') G.w) ≤ Q → Z = Z')
    (hloc : ∀ Z (r : RZs X la G.N (Ω Z) (gF Z) G.w), ∃ a p : ↥(Frac0 X la G.w),
      (∀ Q : Ideal ↥(Frac0 X la G.w), Q.IsPrime → Jid X la G.w ≤ Q →
        RingHom.ker (phiZ X la G.N (Ω Z) (gF Z) G.w) ≤ Q → p ∉ Q) ∧
      phiZ X la G.N (Ω Z) (gF Z) G.w p * r = phiZ X la G.N (Ω Z) (gF Z) G.w a)
    (hgen : IsGen (OsK X la G.w) (resF G la g0)) (hB : InBasis G la) :
    letI : ∀ Z, Module (Kp X la G.N) (RZs X la G.N (Ω Z) (gF Z) G.w ⧸
        Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w)) := fun Z =>
      ((Ideal.Quotient.mk (Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w))).comp
        (algebraMap (Kp X la G.N) (RZs X la G.N (Ω Z) (gF Z) G.w))).toModule
    (∃ e : SectionSheafQuotient X la G.w wF ≃ₗ[Kp X la G.N] (∀ Z, RZs X la G.N (Ω Z) (gF Z) G.w ⧸
        Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w)),
      ∀ (F : B.Cusp j wF) (Z : ι),
        e (resF G la F) Z * Ideal.Quotient.mk (Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w))
          (lwZ X la G.N (Ω Z) (gF Z) G.w (algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF g0)))) =
        Ideal.Quotient.mk (Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w))
          (lwZ X la G.N (Ω Z) (gF Z) G.w (algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF F))))) ∧
    G.del = ∑ᶠ Z, Module.finrank (Kp X la G.N) (RZs X la G.N (Ω Z) (gF Z) G.w ⧸
        Ideal.map (phiZ X la G.N (Ω Z) (gF Z) G.w) (Jid X la G.w)) := by
  have hs : ∀ m : SectionSheafQuotient X la G.w wF, ∃ b : ↥(Frac0 X la G.w), b • resF G la g0 = m := by
    intro m
    obtain ⟨u, hu⟩ := hgen.2 m
    obtain ⟨b, rfl⟩ := toOsK_surjective X la G.w u
    exact ⟨b, (fractionToIntegralSection_smul_eq X G la b _).symm.trans hu⟩
  have hk : ∀ b : ↥(Frac0 X la G.w), b • resF G la g0 = 0 ↔ b ∈ Jid X la G.w := by
    intro b
    rw [← fractionToIntegralSection_smul_eq, ← toOsK_eq_zero_iff]
    refine ⟨fun hb => hgen.1 (hb.trans (zero_smul _ _).symm), fun hb => by rw [hb, zero_smul]⟩
  obtain ⟨⟨e, he⟩, hn⟩ := exists_equiv_pi (Jid X la G.w) (fun Z => phiZ X la G.N (Ω Z) (gF Z) G.w) hinj hone hloc
    (resF G la g0) hs hk (tL G la) hB.1 hB.2
  refine ⟨⟨e, fun F Z => ?_⟩, hn⟩
  obtain ⟨b, hb⟩ := hs (resF G la F)
  have h1 := he b Z
  rw [hb] at h1
  exact (congrArg (· * _) h1).trans (ratio_eq X G la (Ω Z) (gF Z) g0 F b hb)
end GlobalTheory.SectionProduct
