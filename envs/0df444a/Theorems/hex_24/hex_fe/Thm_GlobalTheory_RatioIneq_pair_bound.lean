-- Prove2me | Theorems.hex_24.hex_fe.Thm_GlobalTheory_RatioIneq_pair_bound
-- name    : GlobalTheory.RatioIneq.pair_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:31:14.655604+00:00
-- url     : https://prove2.me/theorems/24fefb75-5389-5139-a10c-f83e331ed9cc
-- title:
--   Ratio Ineq: pair bound
-- statement:
--   The Ratio Ineq construction uses the pair bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAddInvLeOfConsecutiveRatioBounds.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAddInvLeOfConsecutiveRatioBounds.lean#L47-L59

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

theorem GlobalTheory.RatioIneq.pair_bound (a : ℕ) (t ρ : ℝ) (ht : 0 < t) (hρ : 1 ≤ ρ) (r : Fin a → ℝ)
    (hr : ∀ i, 0 < r i)
    (hlo : ∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i)
    (hhi : ∀ i j : Fin a, (j : ℕ) = i + 1 → r i ≤ ρ * r j) (i k : Fin a) :
    r i ≤ (max 1 t⁻¹ * ρ) ^ a * r k := by sorry
