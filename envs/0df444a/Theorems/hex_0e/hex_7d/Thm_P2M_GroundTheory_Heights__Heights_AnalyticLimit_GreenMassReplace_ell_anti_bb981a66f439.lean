-- Prove2me | Theorems.hex_0e.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_ell_anti_bb981a66f439
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_ell_anti_bb981a66f439
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:41.803691+00:00
-- url     : https://prove2.me/theorems/0e7dc611-172c-4d48-8714-2a667a3c649e
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace ell anti bb981a66f439: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace ell anti bb981a66f439
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace ell anti bb981a66f439 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace ell anti bb981a66f439 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplace.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplace.lean#L22-L23

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_51.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassReplace
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_92.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceKappa
import Definitions.hex_d4.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplace
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable logNormSec)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_ell_anti_bb981a66f439 {t t₀ : ℝ} (ht : 0 < t) (htt : t ≤ t₀) : ell t₀ ≤ ell t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassReplace».«ell_anti» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_ell_anti_bb981a66f439
