-- Prove2me | solution 1 for Formalism.MainNotions.AdmissibleBoundsFromSource.family_first_package_of_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:26.387242+00:00
-- url     : https://prove2.me/submissions/db9a037f-b107-4591-b7d7-43df8b8fd072

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_79.hex_1b.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_family_moment_bounds_of_source
import Theorems.hex_13.hex_12.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_stabiliser_family_of_definite
import Theorems.hex_ec.hex_0b.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_family_ev_bound_of_source
import Theorems.hex_ce.hex_e4.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_norm_bound_family_of_theorem
import Theorems.hex_1d.hex_8d.Thm_Formalism_MainNotions_UniformConstantsAndStatements_family_ev_bound_of_source
import Theorems.hex_69.hex_7e.Thm_Formalism_MainNotions_UniformConstantsAndStatements_family_count_bound_of_source
import Theorems.hex_54.hex_1f.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_norm_bound_family_of_theorem
import Theorems.hex_02.hex_45.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_stabiliser_family_of_definite
import Theorems.hex_88.hex_36.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_ev_bound_of_source
import Theorems.hex_7a.hex_5d.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_norm_bound_family_of_theorem
import Theorems.hex_e9.hex_d6.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_ev_bound_seven_of_source
import Theorems.hex_52.hex_ee.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_moment_bounds_of_source
import Theorems.hex_52.hex_c3.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_count_bound_of_source
import Theorems.hex_de.hex_15.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_volume_lower_of_source
import Theorems.hex_6a.hex_eb.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_volume_upper_of_source
import Theorems.hex_27.hex_67.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_size_bounds_of_source
import Theorems.hex_b8.hex_33.Thm_Formalism_MainNotions_under_a
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace AdmissibleBoundsFromSource
theorem _root_.solution (g : UniformConstantsAndStatements.Given) (ca : AdmissibleBoundsFromSource.AdmC)
    (pExp : PX.ExpF Fm) (pId : PX.IdCellF Fm) (p2a : PX.TwoAF Fm) (familyVolumeLowerBound : PX.FamilyVanishingCondition Fm) (pIdG : PX.FamilyIdentityCondition Fm)
    (familyStandingLowerBound : PX.FamilyFirstSumAtLeastOne Fm) (pAbs : PX.PairAbsF Fm)
    (lWeyl : AdmissibleBoundsFromSource.FamilyWeylDimension Fm ⟨g.C0, g.Cg, g.cb, g.Cu, g.cT, g.CT⟩) (iMass : AdmissibleBoundsFromSource.FamilyTwelfthHypothesis)
    (h29b : NonGenericAndKTwoTheorems.Conclusion2Family Fm) (h29c : NonGenericAndKTwoTheorems.Conclusion3Family Fm) (h28 : AuxiliaryNormPrimes.OrbitValuationBound Fm ca.cL)
    (hN1 : UniformConstantsAndStatements.ConclusionF1 Fm g ca.cN ca.CN) (hN2 : UniformConstantsAndStatements.ConclusionF2 Fm g ca.CE)
    (h27 : LocalBesselAndTopKernel.ConclusionF1 Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.CA ca.CA' ca.Ce)
    (h27a : LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT) (h27b : LocalBesselAndTopKernel.TheoremThreePassage Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.C1)
    (h27c : LocalBesselAndTopKernel.FamilyLowestKType Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.C2)
    (h27f : LocalBesselAndTopKernel.FamilyLocalBesselBoundWithCharacter Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.c5 ca.CA)
    (h27g : LocalBesselAndTopKernel.FamilyTopBound Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.ep0 ca.CV) :
    AdmissibleBoundsFromSource.FirstFiltrationHypotheses Fm ⟨g.C0, g.Cg, g.cb, g.Cu, g.cT, g.CT⟩ ca :=
  ⟨under_a Fm pExp _ _ _ _ _ _ (fun _ _ h => h), under_a Fm pId _ _ _ _ _ _ (fun _ _ h => h),
    AdmissibleBoundsFromSource.stabiliser_family_of_definite Fm _ h29c,
    under_a Fm p2a _ _ _ _ _ _ (fun _ _ h u u' Φ hS _ hs => h u u' Φ hS hs),
    AdmissibleBoundsFromSource.family_ev_bound_of_source Fm _ h29b, AdmissibleBoundsFromSource.norm_bound_family_of_theorem Fm _ _ _ h28, AdmissibleBoundsFromSource.family_ev_bound_seven_of_source Fm g _ _ hN1, AdmissibleBoundsFromSource.family_moment_bounds_of_source Fm g _ hN2,
    AdmissibleBoundsFromSource.family_count_bound_of_source Fm _ _ _ _ h27,
    ⟨lWeyl, AdmissibleBoundsFromSource.family_volume_lower_of_source Fm _ _ _ h27g, AdmissibleBoundsFromSource.family_volume_upper_of_source Fm _ _ _ h27g⟩, iMass,
    AdmissibleBoundsFromSource.family_size_bounds_of_source Fm _ _ _ _ _ h27a h27b h27c h27f,
    OwnEv.mono (fun _ _ _ _ hh hy u u' => ⟨hh.1 hy u u', hh.2.1 hy u u', hh.2.2 hy u u'⟩)
      (OwnEv.and (familyVolumeLowerBound g.C0 g.Cg g.cb g.Cu g.cT g.CT)
        (OwnEv.and (pIdG g.C0 g.Cg g.cb g.Cu g.cT g.CT) (familyStandingLowerBound g.C0 g.Cg g.cb g.Cu g.cT g.CT))),
    under_a Fm pAbs _ _ _ _ _ _ (fun _ _ h => h)⟩
end AdmissibleBoundsFromSource
end Formalism.MainNotions
