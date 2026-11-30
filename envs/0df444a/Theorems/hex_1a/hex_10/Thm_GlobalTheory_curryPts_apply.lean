-- Prove2me | Theorems.hex_1a.hex_10.Thm_GlobalTheory_curryPts_apply
-- name    : GlobalTheory.curryPts_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:21:59.607402+00:00
-- url     : https://prove2.me/theorems/1a106b4e-2ad1-5388-885f-4a554fdb619d
-- title:
--   Global Theory: curry Pts apply
-- statement:
--   The Global Theory construction uses the curry Pts apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConstantCoeffDpolyOfAdditiveTaylorPts.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConstantCoeffDpolyOfAdditiveTaylorPts.lean#L108-L109

import Mathlib
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory
variable {m n d d' : ℕ}

theorem GlobalTheory.curryPts_apply (z : Fin n × Fin d → ℂ) (j : Fin n) (i : Fin d) :
    curryPts n d z j i = z (j, i) := by sorry

attribute [defeq] GlobalTheory.curryPts_apply
