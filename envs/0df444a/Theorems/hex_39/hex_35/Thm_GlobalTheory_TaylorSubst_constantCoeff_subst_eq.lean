-- Prove2me | Theorems.hex_39.hex_35.Thm_GlobalTheory_TaylorSubst_constantCoeff_subst_eq
-- name    : GlobalTheory.TaylorSubst.constantCoeff_subst_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:06.748917+00:00
-- url     : https://prove2.me/theorems/39356ff5-72fc-5e5a-a9dc-9a9fbe8c203a
-- title:
--   Taylor Subst: constant Coeff subst eq
-- statement:
--   The Taylor Subst construction uses the constant Coeff subst eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesTaylorSubstFirstOrder.lean#L21-L24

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

theorem GlobalTheory.TaylorSubst.constantCoeff_subst_eq (χ u : PowerSeries k) (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (χ.subst u : PowerSeries k) = PowerSeries.constantCoeff χ := by sorry
