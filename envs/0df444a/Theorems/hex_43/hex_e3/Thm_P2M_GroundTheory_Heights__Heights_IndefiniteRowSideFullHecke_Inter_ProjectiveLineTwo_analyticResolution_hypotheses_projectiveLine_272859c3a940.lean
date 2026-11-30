-- Prove2me | Theorems.hex_43.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ProjectiveLineTwo_analyticResolution_hypotheses_projectiveLine_272859c3a940
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ProjectiveLineTwo_analyticResolution_hypotheses_projectiveLine_272859c3a940
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T15:39:04.61022+00:00
-- url     : https://prove2.me/theorems/43e344b0-f318-5015-a326-d0fe8a608f4c
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Projective Line Two analytic Resolution hypotheses projective Line 272859c3a940: P2 M Ground Theory Heights  Heights Indefinite
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Projective Line Two analytic Resolution hypotheses projective Line 272859c3a940 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Projective Line Two analytic Resolution hypotheses projective Line 272859c3a940 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AnalyticResolutionHypothesesProjectiveLine.lean#L654-L663
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AnalyticResolutionHypothesesProjectiveLine.lean#L654-L663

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ProjectiveLineTwo_analyticResolution_hypotheses_projectiveLine_272859c3a940 :
    IsProjVar (⊥ : Ideal (MRing ι1 ℂ)) (0 + 1) ∧ Nonempty (Res ι1 ⊥ (0 + 1)) ∧
    (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℂ)) (Xj 0), Nonempty (Res ι1 W 0)) ∧ (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℂ)) (Xj 1), Nonempty (Res ι1 W 0)) ∧
    (∀ j, IsSmoothMetric ⊥ ((![] : Fin 0 → HLine ι1) j)) ∧ IsSmoothMetric ⊥ fubiniStudyLine ∧
    IsSmoothMetric ⊥ fsTw ∧ IsFormSec (⊥ : Ideal (MRing ι1 ℂ)) fubiniStudyLine (Xj 0) ∧ IsFormSec (⊥ : Ideal (MRing ι1 ℂ)) fsTw (Xj 1) ∧
    (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℂ)) (Xj 0), W ∉ comps ⊥ (Xj 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«ProjectiveLineTwo».«analyticResolution_hypotheses_projectiveLine» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ProjectiveLineTwo_analyticResolution_hypotheses_projectiveLine_272859c3a940
