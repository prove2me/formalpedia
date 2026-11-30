-- Prove2me | Theorems.hex_24.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:50:16.764276+00:00
-- url     : https://prove2.me/theorems/24d9a1f9-0a99-5e0d-a1a7-e9c728841eac
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Coefficient Limit proof 089fa98b051a: P2 M Ground Theory Heights  Heights Analytic Limit Coefficient Limit proof 089fa98b051a
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Coefficient Limit proof 089fa98b051a construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Coefficient Limit proof 089fa98b051a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Convergence.lean#L152-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Convergence.lean#L152-L220

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_37.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Convergence
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5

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
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a (hW : WeightCocycle.Statement)
    (hPol : PolynomialInWeights.Statement) : CoefficientLimit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«CoefficientLimit».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a
