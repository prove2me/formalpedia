-- Prove2me | solution 1 for Formalism.MainNotions.NonGenericAndKTwoTheorems.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:59.178652+00:00
-- url     : https://prove2.me/submissions/4432402b-b0cb-4048-8601-909896589463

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
import Theorems.hex_04.hex_56.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_integrality_of_commutation
import Theorems.hex_35.hex_c1.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_integrality_of_commutation
import Theorems.hex_2c.hex_f5.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_integrality_of_commutation
import Theorems.hex_a7.hex_48.Thm_Formalism_MainNotions_under_b
import Theorems.hex_c0.hex_30.Thm_Formalism_MainNotions_under_bG
import Theorems.hex_a8.hex_98.Thm_Formalism_MainNotions_family_mass_bound_of_source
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
namespace NonGenericAndKTwoTheorems
theorem _root_.solution (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Gv : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Cnt.GaugeVol (Fm.D x i))
    (hCl : 2 < sCl Fm) (hC' : 1 ≤ sC' Fm)
    (p2a : PX.TwoAgF Fm) (pExp : PX.ExpF Fm) (pId : PX.IdCellF Fm) (familyVolumeLowerBound : PX.FamilyVanishingCondition Fm) (pG : PX.GDrF Fm At)
    (pCells : PX.CellsF Fm At) (pSize : PX.SizeF Fm) (pVol : PX.MassVolF Fm Gv)
    (lSchur : NonGenericAndKTwoTheorems.adm7) (lMink : NonGenericAndKTwoTheorems.adm11) (familyMassRatio : NonGenericAndKTwoTheorems.FamilyMassFirstHypothesis Fm) (familyMassSecondLine : NonGenericAndKTwoTheorems.FamilyMassSecondHypothesis Fm)
    (h71 : ∀ Cg cb Cu cT CT C0 : ℝ, FrobeniusProjectedBounds.ConclusionF1 Fm At Cg cb Cu cT CT C0)
    (h28b1 : ∀ Cg cb Cu cT CT C0 : ℝ, VanishingOnXAndXPlusMass.Conclusion1Family Fm Cg cb Cu cT CT C0 1)
    (h28b2 : VanishingOnXAndXPlusMass.Conclusion2Family Fm) (h28b3 : VanishingOnXAndXPlusMass.Conclusion3Family Fm) (familyMassExponential : NonGenericAndKTwoTheorems.FamilyMassLatticeBound Fm) : NonGenericAndKTwoTheorems.AdmF Fm At Gv :=
  ⟨fun _ _ _ _ _ _ => under_b Fm p2a _ _ _ _ _ _ (fun _ _ h => h),
    fun _ _ _ _ _ _ => under_b Fm pExp _ _ _ _ _ _ (fun _ _ h => h),
    fun Cg cb Cu cT CT C0 => OwnEv.mono
      (fun _ _ _ _ hh hx => NonGenericAndKTwoTheorems.integrality_of_commutation _ _ _ _ _ _ _ _ _ _ _ (fun hy => hh.1 ⟨hy.2.1, hy.1, hy.2.2⟩) (hh.2 hx))
      (OwnEv.and (pId C0 Cg cb Cu cT CT) (h71 Cg cb Cu cT CT C0)),
    fun _ _ _ _ _ _ => under_b Fm familyVolumeLowerBound _ _ _ _ _ _ (fun _ _ h => h),
    fun _ _ _ _ _ _ => under_bG Fm pG _ _ _ _ _ _ (fun _ _ _ h => h),
    pCells, lSchur, pSize, familyMassRatio, familyMassSecondLine, family_mass_bound_of_source Fm hCl hC' h28b1, pVol, h28b2, h28b3, lMink, familyMassExponential⟩
end NonGenericAndKTwoTheorems
end Formalism.MainNotions
