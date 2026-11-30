-- Prove2me | Theorems.hex_30.hex_2b.Thm_GlobalTheory_RatioIneq_le_max_one_of_pow_le
-- name    : GlobalTheory.RatioIneq.le_max_one_of_pow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:31:15.87913+00:00
-- url     : https://prove2.me/theorems/302b4f5e-f80c-546e-867e-e2c5e4b7de71
-- title:
--   Ratio Ineq: le max one of pow le
-- statement:
--   The Ratio Ineq construction uses the le max one of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAddInvLeOfConsecutiveRatioBounds.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAddInvLeOfConsecutiveRatioBounds.lean#L61-L64

import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAddInvLeOfConsecutiveRatioBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
open GlobalTheory GlobalTheory.RatioIneq

theorem GlobalTheory.RatioIneq.le_max_one_of_pow_le {x c : ℝ} {a : ℕ} (ha : a ≠ 0) (h : x ^ a ≤ c) : x ≤ max 1 c := by sorry
