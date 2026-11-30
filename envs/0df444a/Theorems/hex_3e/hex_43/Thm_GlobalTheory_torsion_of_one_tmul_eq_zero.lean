-- Prove2me | Theorems.hex_3e.hex_43.Thm_GlobalTheory_torsion_of_one_tmul_eq_zero
-- name    : GlobalTheory.torsion_of_one_tmul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:00.069284+00:00
-- url     : https://prove2.me/theorems/3e43b09c-24d5-4767-9ecd-45b8603a5000
-- title:
--   Global Theory: torsion of one tmul eq zero
-- statement:
--   The Global Theory construction uses the torsion of one tmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalSequenceContinuityAll.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalSequenceContinuityAll.lean#L6-L21

import Mathlib
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Polynomial
open GlobalTheory

theorem GlobalTheory.torsion_of_one_tmul_eq_zero (D K M : Type) [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [FaithfulSMul D K] [AddCommGroup M] [Module D M] (m : M)
    (h : (1 : K) ⊗ₜ[D] m = 0) : ∃ d : D, d ≠ 0 ∧ d • m = 0 := by sorry
