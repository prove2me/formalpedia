-- Prove2me | Theorems.hex_3f.hex_6c.Thm_GlobalTheory_finrank_inf_ker_add_one_of_ne_zero
-- name    : GlobalTheory.finrank_inf_ker_add_one_of_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:16.20279+00:00
-- url     : https://prove2.me/theorems/3f6cfbd6-3462-4726-8f80-88d49cbfdfd0
-- title:
--   Global Theory: finrank inf ker add one of ne zero
-- statement:
--   The Global Theory construction uses the finrank inf ker add one of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankInfKerAddOneOfNeZero.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankInfKerAddOneOfNeZero.lean#L7-L24

import Mathlib
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module

theorem GlobalTheory.finrank_inf_ker_add_one_of_ne_zero (K : Type) [Field K] (r : ℕ)
    (V : Submodule K (Fin r → K)) (f : (Fin r → K) →ₗ[K] K) (h : ∃ v ∈ V, f v ≠ 0) :
    Module.finrank K (V ⊓ LinearMap.ker f : Submodule K (Fin r → K)) + 1 =
      Module.finrank K V := by sorry
