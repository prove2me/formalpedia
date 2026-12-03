-- Prove2me | solution 1 for GlobalTheory.PairTop.value_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:39.96993+00:00
-- url     : https://prove2.me/submissions/ebc816c7-8b9f-4688-b615-40eda6cd6b5e

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Geofix
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IoConstOfMem
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Definitions.hex_58.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelLogCoordsStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_a5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitEdgeClassKummerDlogCongruence
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_de.hex_33.Thm_GlobalTheory_Glue_Prim_mul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_KumDlog_IsDer_sub
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_4b.hex_1c.Thm_GlobalTheory_QFam_HasQ_sub
import Theorems.hex_95.hex_b5.Thm_GlobalTheory_QFam_QAllSubring_add
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_QFam_QAllSubring_mul
import Theorems.hex_37.hex_22.Thm_GlobalTheory_QFam_QAllSubring_sub
import Theorems.hex_a5.hex_d1.Thm_GlobalTheory_QFam_QConj_add
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_QFam_QConj_mul
import Theorems.hex_a4.hex_3f.Thm_GlobalTheory_QFam_QConj_sub
import Theorems.hex_02.hex_07.Thm_GlobalTheory_SiegTwo_Form_mul
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_5e.hex_c4.Thm_GlobalTheory_Sieg_Gal_Cj_sub
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_Sieg_Gal_Rel_sub
import Theorems.hex_3c.hex_85.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_add
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_8c.hex_23.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_sub
import Theorems.hex_b6.hex_41.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_add
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_25.hex_ed.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_sub
import Theorems.hex_d7.hex_fc.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_add
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_d2.hex_9a.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_sub
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PairTop
variable {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
namespace GlobalTheory.PairTop
theorem _root_.solution {n c0 : ℕ} {Q go o gx x Ia Ja Ib Jb za zb : Ωl} {A₁ g B₁ h : ℤ} {t : ℕ}
    (hlaw : Cong p n ((p : Ωl) ^ c0 * Q) (go - o - (p : Ωl) ^ c0 * (Ia * Jb - Ja * Ib) * (t : Ωl)))
    (h2 : Cong p n ((p : Ωl) * o) x) (h3 : Cong p n ((p : Ωl) * go) gx)
    (ha : Cong p n Ia (-(A₁ : Ωl) * za)) (hja : Cong p n ((p : Ωl) * Ja) (-(p : Ωl) * (g : Ωl) * za))
    (hb : Cong p n Ib (-(B₁ : Ωl) * zb)) (hjb : Cong p n ((p : Ωl) * Jb) (-(p : Ωl) * (h : Ωl) * zb))
    (iIa : IsInt p Ia) (iIb : IsInt p Ib) (iza : IsInt p za) (izb : IsInt p zb) :
    Cong p n ((p : Ωl) ^ (c0 + 1) * Q)
      (gx - x - (((p : ℤ) ^ (c0 + 1) * (A₁ * h - g * B₁) * (t : ℤ) : ℤ) : Ωl) * (za * zb)) := by
  obtain ⟨z1, i1, e1⟩ := hlaw
  obtain ⟨z2, i2, e2⟩ := h2
  obtain ⟨z3, i3, e3⟩ := h3
  obtain ⟨w1, j1, f1⟩ := ha
  obtain ⟨w2, j2, f2⟩ := hja
  obtain ⟨w3, j3, f3⟩ := hb
  obtain ⟨w4, j4, f4⟩ := hjb
  have ii : ∀ m : ℤ, IsIntegral (O0 p) (m : Ωl) := Basic.isInt_intCast
  refine ⟨((p : ℤ) : Ωl) * z1 + z3 - z2 - (((p : ℤ) ^ c0 * (t : ℤ) : ℤ) : Ωl) *
    (Ia * w4 - (((p : ℤ) * h : ℤ) : Ωl) * zb * w1 - Ib * w2 + (((p : ℤ) * g : ℤ) : Ωl) * za * w3), ?_, ?_⟩
  · exact ((((ii _).mul i1).add i3).sub i2).sub ((ii _).mul ((((IsIntegral.mul iIa j4).sub (((ii _).mul izb).mul j1)).sub
      (IsIntegral.mul iIb j2)).add (((ii _).mul iza).mul j3)))
  · push_cast
    linear_combination (p : Ωl) * e1 + e3 - e2 - (p : Ωl) ^ c0 * (t : Ωl) *
      (Ia * f4 - (p : Ωl) * (h : Ωl) * zb * f1 - Ib * f2 + (p : Ωl) * (g : Ωl) * za * f3)
end GlobalTheory.PairTop
