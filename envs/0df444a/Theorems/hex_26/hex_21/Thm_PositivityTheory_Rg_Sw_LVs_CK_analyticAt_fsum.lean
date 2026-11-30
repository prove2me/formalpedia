-- Prove2me | Theorems.hex_26.hex_21.Thm_PositivityTheory_Rg_Sw_LVs_CK_analyticAt_fsum
-- name    : PositivityTheory.Rg.Sw.LVs.CK.analyticAt_fsum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:46:03.50101+00:00
-- url     : https://prove2.me/theorems/26215f34-bc54-4f57-8312-ef7ef5ce1e27
-- title:
--   CK: analytic At fsum
-- statement:
--   The CK construction uses the analytic At fsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AnalyticDeterminants/FderivDeterminantPowerColumnSum.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AnalyticDeterminants/FderivDeterminantPowerColumnSum.lean#L42-L53

import Mathlib
import Definitions.hex_82.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_AnalyticAtDeterminantPowerZeroInt
import Definitions.hex_07.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_FderivDeterminantPowerColumnSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

theorem PositivityTheory.Rg.Sw.LVs.CK.analyticAt_fsum (t : ℤ) (c : Fin N) (X0 : Matrix (Fin N) (Fin (N + 1)) ℂ) (h : (1 + piF X0).det ≠ 0) :
    AnalyticAt ℂ (fsum t c) X0 := by sorry
