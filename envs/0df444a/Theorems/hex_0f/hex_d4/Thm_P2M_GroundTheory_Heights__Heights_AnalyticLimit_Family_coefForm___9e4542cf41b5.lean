-- Prove2me | Theorems.hex_0f.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm___9e4542cf41b5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm___9e4542cf41b5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:33.078134+00:00
-- url     : https://prove2.me/theorems/0fd45e56-e4d7-5d0a-90e8-e060012600cf
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form   9e4542cf41b5: P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form   9e4542cf41b5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form   9e4542cf41b5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Family coef Form   9e4542cf41b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L305-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L305-L309

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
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
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm___9e4542cf41b5 (F : Family A) (a : LocPot X) (x : Option (Fin F.m) → ℝ) (t : ℝ)
    (z y : X) : (F.coefForm a x t).φ z y = (F.coefRefForm a x).φ z y + F.coefWeight x t y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«Family».«coefForm_φ» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm___9e4542cf41b5
