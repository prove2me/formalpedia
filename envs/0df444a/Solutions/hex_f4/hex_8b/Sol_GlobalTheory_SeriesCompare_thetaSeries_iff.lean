-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.thetaSeries_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:24.238536+00:00
-- url     : https://prove2.me/submissions/9744e739-85ae-4f6f-8029-f67ef0f72763

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegra
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralGauge
import Definitions.hex_ff.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumDHomDegenerationValuesFieldExtension
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevel
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_0a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueDescentAutomorphismInvariantMorphismStatement
import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisedIsoCommutesFieldAutomorphismOfTorsionStatement
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoPolarisedAbelianSchemesDvrOfFieldExtensStatement
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPullbackDegenerationOfValuesIsoDvrStatement
import Definitions.hex_cc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricValuesIsoOfIdentificationDvrStatement
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Theorems.hex_61.hex_ad.Thm_GlobalTheory_Ex_GtValues_points_correspond
import Theorems.hex_db.hex_ff.Thm_GlobalTheory_Ex_NumOf_pt_unique
import Theorems.hex_c3.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaTowerRecognition_ThetaSum_hasSum
import Theorems.hex_e1.hex_f7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaTowerRecognition_qPt_unique
import Theorems.hex_90.hex_65.Thm_GlobalTheory_LevelCompat_qkToAkU_level
import Theorems.hex_34.hex_80.Thm_GlobalTheory_SeriesCompare_admissible_base_of_complete_dvr
import Theorems.hex_7b.hex_c7.Thm_GlobalTheory_SeriesCompare_charZero_of
import Theorems.hex_85.hex_58.Thm_GlobalTheory_SeriesCompare_exists_one_lt_norm
import Theorems.hex_3d.hex_9b.Thm_GlobalTheory_SeriesCompare_exists_pt
import Theorems.hex_d7.hex_11.Thm_GlobalTheory_SeriesCompare_exists_val
import Theorems.hex_a7.hex_4f.Thm_GlobalTheory_SeriesCompare_summable_of_data
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_f6.hex_47.Thm_GlobalTheory_isSemiAbelian_of_unifPre_dvr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
theorem solution : ThetaSeriesSt ↔ TXSt ∧ EVSt := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro V _ _ _ I hV rfl D A G _ _ - U C _ _ _ _ _ _ hC N ν m hm Ix p q x hx hq
      obtain ⟨v, hv, H⟩ := (h V hV D A G U C hC N ν m hm Ix p x hx).1
      have e : ∀ i, N.tx m (q i) = v i := fun i => ((hv i).hasSum (hq i)).2
      simpa only [e] using H
    · rintro V _ _ _ I hV rfl D A G _ _ - U C _ _ _ _ _ _ hC N ν m hm Ix p q x hx hq j hj p₀ q₀ z hz hq₀
      obtain ⟨v, hv, H⟩ := (h V hV D A G U C hC N ν m hm Ix p x hx).2 j (by omega) p₀ z hz
      have e : ∀ i, N.ev m (q i) q₀.1.2 = v i := fun i => by
        obtain ⟨q', g, h₁, h₂, h₃⟩ := hv i
        rw [qPt_unique ν (hq i) h₁, ν.pt_unique hq₀.2 h₂]
        exact h₃.tsum_eq
      simpa only [e] using H
  · rintro ⟨hT, hE⟩ V _ _ _ hV D A G _ _ U C _ _ _ _ _ hC N ν m hm Ix p x hx
    letI : NontriviallyNormedField C := ⟨exists_one_lt_norm hV hC⟩
    haveI : CharZero C := charZero_of hV
    haveI := hV.1
    haveI := hV.2.2
    have hG : IsSemiAbelian G := isSemiAbelian_of_unifPre_dvr V D A G U.toUnifPre
    choose q hq using fun i => exists_val D.psi_even D.tau_bimult ν (p i)
    refine ⟨⟨fun i => N.tx m (q i), fun i => ⟨q i, hq i, (summable_of_data hV D hC ν hm _).1.hasSum⟩,
      hT V _ hV rfl D A G hG U C hC N ν m hm Ix p q x hx hq⟩, fun j hj r z hz => ?_⟩
    obtain ⟨s, hs⟩ := exists_val D.psi_even D.tau_bimult ν r
    obtain ⟨r₄, hr₄⟩ := exists_pt D.psi_even D.tau_bimult ν (up (rfl : j * 4 = j * 4) s)
    have e₁ : r₄.y = 4 • r.y := by
      rw [← hr₄.1, ← hs.1, ← map_nsmul]; rfl
    have e₂ : r₄.g = r.g :=
      ((GtValues.points_correspond V _ D.psi_even D.tau_bimult C N ν).2.1 s.1.2).unique hr₄.2 hs.2
    have hz₄ := ((LevelCompat.qkToAkU_level firstFiveLaws V _ (admissible_base_of_complete_dvr hV) D A G hG U C j 4 (j * 4) hj (by norm_num) rfl
      r r₄ z).1 e₁ e₂).1 hz
    have Q := hE V _ hV rfl D A G hG U C hC N ν m hm Ix p q x hx hq (j * 4) (by omega) r₄ _ z hz₄ hr₄
    exact ⟨fun i => N.ev m (q i) s.1.2,
      fun i => ⟨q i, s.1.2, hq i, hs.2, ((summable_of_data hV D hC ν hm _).2 j hj.ne' s).hasSum⟩, Q⟩
