-- Prove2me | Theorems.hex_16.hex_cb.Thm_GlobalTheory_TaylorSubst_X_pow_dvd_sub_trunc
-- name    : GlobalTheory.TaylorSubst.X_pow_dvd_sub_trunc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:06.36986+00:00
-- url     : https://prove2.me/theorems/16cb7dd4-3767-4e0c-ad43-6a93e8e0e864
-- title:
--   Taylor Subst: X pow dvd sub trunc
-- statement:
--   The Taylor Subst construction uses the X pow dvd sub trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L26-L30

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.TaylorSubst
variable {k : Type} [Field k]

theorem GlobalTheory.TaylorSubst.X_pow_dvd_sub_trunc (χ : PowerSeries k) (n : ℕ) :
    (PowerSeries.X : PowerSeries k) ^ n ∣ χ - (PowerSeries.trunc n χ : PowerSeries k) := by sorry
