-- Prove2me | Theorems.hex_11.hex_08.Thm_P2M_GroundTheory_Global_Quadratic_classNumber_eq_of_discr_neg__c5c8b703a40f
-- name    : P2M_GroundTheory_Global_Quadratic_classNumber_eq_of_discr_neg__c5c8b703a40f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:04:40.549342+00:00
-- url     : https://prove2.me/theorems/1108c01c-3e3e-5f1f-8610-d50575bdc1d0
-- title:
--   P2 M Ground Theory Global Quadratic class Number eq of discr neg  c5c8b703a40f: P2 M Ground Theory Global Quadratic class Number eq of discr neg  c5c8b703a40f
-- statement:
--   The P2 M Ground Theory Global Quadratic class Number eq of discr neg  c5c8b703a40f construction uses the P2 M Ground Theory Global Quadratic class Number eq of discr neg  c5c8b703a40f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L168-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L168-L171

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Global_Quadratic_classNumber_eq_of_discr_neg__c5c8b703a40f (hd : discr K < 0) :
    (classNumber K : ℂ) = torsionOrder K * Real.sqrt |(discr K : ℝ)| *
      DirichletCharacter.LFunction (kroneckerChar K) 1 / (2 * π) := by sorry

alias «GroundTheory».«Global».«Quadratic».«classNumber_eq_of_discr_neg'» := P2M_GroundTheory_Global_Quadratic_classNumber_eq_of_discr_neg__c5c8b703a40f
