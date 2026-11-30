-- Prove2me | Theorems.hex_34.hex_20.Thm_GlobalTheory_Chamber_DampedCone_rt_inner_wt_pos
-- name    : GlobalTheory.Chamber.DampedCone.rt_inner_wt_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:01.557805+00:00
-- url     : https://prove2.me/theorems/3420bcd4-f31d-53db-a5a6-623572b081d1
-- title:
--   Damped Cone: rt inner wt pos
-- statement:
--   The Damped Cone construction uses the rt inner wt pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L210-L213

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}

theorem GlobalTheory.Chamber.DampedCone.rt_inner_wt_pos {P Q : Finset (SV k)} (h : IsPar P) {u : SV k} (hu : u ∈ P) (hQ : Q ⊆ P.erase u) :
    0 < ⟪rt P u, wt Q u⟫_ℝ := by sorry
