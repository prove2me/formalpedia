-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ResIndep_analyticResolution_hypotheses_projectiveLine_23ee9b4382cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:23:09.356006+00:00
-- url     : https://prove2.me/submissions/c27d7acf-41e9-4483-8a38-e234d61ad49a

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsAtlas
import Definitions.hex_0f.hex_2f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineHomogeneousLift
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_35.hex_df.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeCB
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Theorems.hex_25.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVar_bot_b69818269c95
import Theorems.hex_8d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothMetric_fubiniStudyLine_9bab415027d1
import Theorems.hex_5a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothPot_logH_9659036c08e0
import Theorems.hex_48.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSec_bot_X_ab83996da737

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial MeasureTheory Topology
open scoped ContDiff
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime
  divCycle intNum)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC HoloMap mInt MIntegrable
  logNormSec)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace ResIndep
theorem _root_.solution :
    IsProjVar (⊥ : Ideal (MRing ι1 ℂ)) 1 ∧ (∀ j, IsSmoothPot ⊥ ((![logH fubiniStudyLine] : Fin 1 → _) j)) ∧
    (IsSmoothFn ⊥ (secNorm fubiniStudyLine (Xj 0)) ∨ ∃ (A : HLine ι1) (s : MRing ι1 ℂ),
      IsSmoothMetric ⊥ A ∧ IsFormSec ⊥ A s ∧ secNorm fubiniStudyLine (Xj 0) = secNorm A s) :=
  ⟨isProjVar_bot, fun j => by fin_cases j; exact isSmoothPot_logH (isSmoothMetric_fubiniStudyLine ⊥),
    Or.inr ⟨fubiniStudyLine, Xj 0, isSmoothMetric_fubiniStudyLine ⊥, isSec_bot_X 0, rfl⟩⟩
end ResIndep
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
