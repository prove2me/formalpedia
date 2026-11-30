-- Prove2me | Theorems.hex_2a.hex_38.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_energy_inequality_4b8a2554443f
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_energy_inequality_4b8a2554443f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:40.417916+00:00
-- url     : https://prove2.me/theorems/2a388084-8e0d-5633-b12b-e2d6edfa537b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit projective Line energy inequality 4b8a2554443f: P2 M Ground Theory Heights  Heights Analytic Limit projective Line energy inequality 4b8a2554443f
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit projective Line energy inequality 4b8a2554443f construction uses the P2 M Ground Theory Heights  Heights Analytic Limit projective Line energy inequality 4b8a2554443f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/EnergyStep.lean#L149-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/EnergyStep.lean#L149-L154

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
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
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_energy_inequality_4b8a2554443f :
    mInt p1 (Fin.cons (projectiveLineKaehler.pot + LocPot.ofFun projectiveLineEnergyData.v) projectiveLineEnergyData.T)
        (fun x => -projectiveLineEnergyData.w x) ≤
      mInt p1 (Fin.cons projectiveLineKaehler.pot projectiveLineEnergyData.T) (fun x => -projectiveLineEnergyData.w x) +
        projectiveLineEnergyData.M * projectiveLineKaehler.vol := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«projectiveLine_energy_inequality» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_energy_inequality_4b8a2554443f
