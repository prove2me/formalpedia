-- Prove2me | solution 1 for GlobalTheory.MtRead.half_eq_qpOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:11:50.763315+00:00
-- url     : https://prove2.me/submissions/18b26e62-c79d-4f13-8fa6-f1a2034cbf24

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodBaseDataWeightEqLiftCoeffModuleWeight
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_11.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapRealSubfieldEqIffEqOrIsConjPlace
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_21.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleWeightDescendsToPolynomialModuleStatement
import Definitions.hex_65.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftWeightInfinitesimalCharacterEqDefiniteParamStatement
import Definitions.hex_c6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueCharacterArtinTameGaloisEqTameValueStatement
import Definitions.hex_2e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharactersTypePlacesEqLocalComponentsStatement
import Definitions.hex_5f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseDataTypeCharacterEqLocalComponentStatement
import Definitions.hex_93.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardFrameKeepsMatricesStatement
import Definitions.hex_7a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameKeepsMatricesMatchesRationalPointsStatement
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeightEmbeddingHarmonicPolynomialsLatticesStatement
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicFormsLevelGroupEqTwistLevelStatement
import Definitions.hex_7b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicLevelCharacterEqTwistLevelCharacterStatement
import Definitions.hex_d6.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadingRealSide
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_71.hex_b7.Thm_GlobalTheory_PlacePair_comap_eq_iff
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.MtRead
variable {D : D7}
namespace GlobalTheory.MtRead
theorem _root_.solution {ch : Set (Pl D.host.E)} {Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host}
    (hPq : ∀ v, NG.OverPl (Pq v) v) (hch : ∀ P, IsSplitPl D.host P → (P ∈ ch ↔ P ∈ Set.range Pq)) {s : Finset (PlE D.host)}
    (hs : ∀ P ∈ s, IsSplitPl D.host P) (hc : ∀ P ∈ s, ∀ P', Formalism.BasicNotions.IsConjPl D.host P P' → P' ∈ s) : half ch s = qpOf D Pq s := by
  classical
  ext P
  rw [mem_half, qpOf, Finset.mem_filter]
  refine and_congr_right fun hP => (hch P (hs P hP)).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨v', rfl⟩ v hv
    obtain rfl : v' = v := HeightOneSpectrum.ext ((hPq v').symm.trans hv)
    exact Or.inl rfl
  · let v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) := P.under _
    have hv : NG.OverPl P v := rfl
    rcases h v hv with h | h
    · exact ⟨v, h.symm⟩
    · rcases (GlobalTheory.PlacePair.comap_eq_iff D P (Pq v)).1 (hv.trans (hPq v).symm) with e | e
      · exact ⟨v, e.symm⟩
      · exact absurd (hc P hP _ e) h
end GlobalTheory.MtRead
