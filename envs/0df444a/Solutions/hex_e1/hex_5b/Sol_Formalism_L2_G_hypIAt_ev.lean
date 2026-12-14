-- Prove2me | solution 1 for Formalism.L2.G.hypIAt_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:32:06.553487+00:00
-- url     : https://prove2.me/submissions/ccb2efeb-0b2b-48dd-8b33-48e9c70d8b25

import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_f7.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Definitions.hex_ee.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrvAndKernelCommutationUpToUnitsOfRests
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
import Definitions.hex_3c.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
import Definitions.hex_64.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_WittIdentPI
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Definitions.hex_bb.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Theorems.hex_d6.hex_d7.Thm_Formalism_MainNotions_AuxBlock8_Pf_eps_pos
import Theorems.hex_d4.hex_0b.Thm_Formalism_MainNotions_AuxBlock8_Pf_numMean_ev
import Theorems.hex_86.hex_35.Thm_Formalism_MainNotions_AuxBlock8_Pf_restHypI_ev
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_band_ratio_statement
import Theorems.hex_28.hex_a1.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_large_scale_conditions_hold
import Theorems.hex_4e.hex_db.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_uniform_constant_holds
import Theorems.hex_4c.hex_0f.Thm_Formalism_MainNotions_G_eventually_sizes_admitted
import Theorems.hex_a7.hex_46.Thm_Formalism_MainNotions_G_exists_place
import Theorems.hex_be.hex_b9.Thm_Formalism_MainNotions_G_family_sizes_bound
import Theorems.hex_cd.hex_db.Thm_Formalism_MainNotions_G_windows_of
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
namespace Formalism.L2.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hLa : 0 < Fm.GK.La) (hCN : CornerGLContinuity.FamilyWindowLogBound Fm) :
    Ev Fm fun x i => Joints.HypIAt (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK := by
  obtain ⟨i0⟩ := Fm.Ix_zero
  have heps : 0 < eps := by
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨C31, _, h1⟩ := TopChoiceBounds.family_uniform_constant_holds Fm
  have h1' : Ev Fm fun x i => AuxBlock8.adm1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) C31 := h1
  have h4 : Ev Fm fun x i => AuxBlock8.ArchimedeanSignatureMatching (Fm.D x i) (Fm.L x i) Fm.GK := TopChoiceBounds.family_band_ratio_statement Fm hCN
  have h5 := family_sizes_bound Fm hLa (eps / 48) (by positivity)
  have hx31 : Ev Fm fun x i => CornerGLContinuity.LargeScaleConditions (Fm.D x i) (Fm.L x i) := TopChoiceBounds.family_large_scale_conditions_hold Fm
  obtain ⟨xa, hA⟩ := Filter.eventually_atTop.1 ((AuxBlock8.Pf.numMean_ev eps Fm.GK Fm.GK_nonneg 0 le_rfl).and
    (AuxBlock8.Pf.restHypI_ev eps Fm.GK Fm.GK_nonneg 0 C31))
  obtain ⟨x0, h⟩ := ((((h1'.and h4).and h5).and hx31).and (eventually_sizes_admitted Fm)).and (Ev.x1 Fm)
  refine ⟨max x0 xa, fun x hx i => ?_⟩
  obtain ⟨⟨⟨⟨⟨a1, a4⟩, a5⟩, a31⟩, aSz⟩, hx1⟩ := h x (le_trans (le_max_left _ _) hx) i
  obtain ⟨hNM, hRH⟩ := hA x (le_trans (le_max_right _ _) hx)
  have hxx := Fm.L_x x i hx1
  have hee := Fm.L_eps x i
  have NM := hNM (Fm.D x i) (Fm.L x i) hxx hee aSz.1 a5
  have ZetaZeros := hRH (Fm.D x i) (Fm.L x i) (Fm.Gx x i) hxx hee aSz a5 a4 a1 NM
  obtain ⟨w⟩ := exists_place (Fm.D x i)
  obtain ⟨_, _, _, _, _, _, hLaG⟩ := Fm.fills x hx1 i w
  intro p hc hp0 t0 ht0
  exact ⟨a31.1, a31.2.2 _ hc.2.2.2.1, ZetaZeros p hc hp0 t0 ht0, windows_of Fm.GK (Fm.params x hx1 i) hLaG p t0⟩
end Formalism.L2.G
