-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ProjectivePlaneOverRationals_analyticResolution_hypotheses_projectiveLine_88afe0f39a13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:23:15.418368+00:00
-- url     : https://prove2.me/submissions/ff1c131b-d347-4349-a173-9ee50d05c579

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
import Theorems.hex_c7.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVarQ_bot_ecf9b29198cb
import Theorems.hex_8d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothMetric_fubiniStudyLine_9bab415027d1
import Theorems.hex_48.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSec_bot_X_ab83996da737
import Theorems.hex_1e.hex_df.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_comps_disjoint_45afae22414d
import Theorems.hex_80.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_res_min_extC_bot_1661a4bd1bbe
import Theorems.hex_de.hex_57.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_res_comps_extC_f9852c47db23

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
namespace ProjectivePlaneOverRationals
theorem _root_.solution :
    IsProjVarQ (⊥ : Ideal (MRing ι1 ℚ)) (0 + 1) ∧
    (∀ Z ∈ (extC (⊥ : Ideal (MRing ι1 ℚ))).minimalPrimes, Nonempty (Res ι1 Z (0 + 1))) ∧
    (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℚ)) (Xj 0), ∀ Z ∈ (extC W).minimalPrimes,
      Nonempty (Res ι1 Z 0)) ∧
    (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℚ)) (Xj 1), ∀ Z ∈ (extC W).minimalPrimes,
      Nonempty (Res ι1 Z 0)) ∧
    (∀ j, IsSmoothMetric (extC ⊥) ((![] : Fin 0 → HLine ι1) j)) ∧ IsSmoothMetric (extC ⊥) fubiniStudyLine ∧
    IsSmoothMetric (extC ⊥) fubiniStudyLine ∧ IsFormSec (⊥ : Ideal (MRing ι1 ℚ)) fubiniStudyLine (Xj 0) ∧
    IsFormSec (⊥ : Ideal (MRing ι1 ℚ)) fubiniStudyLine (Xj 1) ∧
    (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℚ)) (Xj 0), W ∉ comps ⊥ (Xj 1)) :=
  ⟨isProjVarQ_bot, res_min_extC_bot 1 projLineResolution, res_comps_extC 0, res_comps_extC 1, fun j => j.elim0,
    isSmoothMetric_fubiniStudyLine _, isSmoothMetric_fubiniStudyLine _, isSec_bot_X 0, isSec_bot_X 1, comps_disjoint⟩
end ProjectivePlaneOverRationals
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
