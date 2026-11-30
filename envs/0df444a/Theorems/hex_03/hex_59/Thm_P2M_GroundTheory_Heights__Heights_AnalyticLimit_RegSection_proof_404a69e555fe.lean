-- Prove2me | Theorems.hex_03.hex_59.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegSection_proof_404a69e555fe
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegSection_proof_404a69e555fe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:50:45.49653+00:00
-- url     : https://prove2.me/theorems/03595d1a-3420-5645-b1f3-c846aa1b214f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Reg Section proof 404a69e555fe: P2 M Ground Theory Heights  Heights Analytic Limit Reg Section proof 404a69e555fe
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Reg Section proof 404a69e555fe construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Reg Section proof 404a69e555fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PRegSection.lean#L10-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PRegSection.lean#L10-L37

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_71.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PRegSection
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegSection_proof_404a69e555fe (hDense : RegYoDense.Statement) (hRC : RegRCont.Statement)
    (hMet : BdMetric.Statement) (hProps : BdSectionProps.Statement)
    (hNorm : BdNormCont.Statement) (hCmp : BdComparison.Statement) : RegSection.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«RegSection».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegSection_proof_404a69e555fe
