-- Prove2me | Theorems.hex_12.hex_52.Thm_GlobalTheory_FlagMeas_CompactAlg_trace_mulLeftRight
-- name    : GlobalTheory.FlagMeas.CompactAlg.trace_mulLeftRight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:25:56.683215+00:00
-- url     : https://prove2.me/theorems/1252eb19-3987-41ba-9f43-dc96b34db976
-- title:
--   Compact Alg: trace mul Left Right
-- statement:
--   The Compact Alg construction uses the trace mul Left Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L90-L96

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.CompactAlg.trace_mulLeftRight (A C : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ _ (LinearMap.mulLeftRight ℂ (A, C)) = A.trace * C.trace := by sorry
