-- Prove2me | Theorems.hex_26.hex_7b.Thm_LateralTheory_E_IdempotentLifting_monic_q
-- name    : LateralTheory.E.IdempotentLifting.monic_q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:26.698966+00:00
-- url     : https://prove2.me/theorems/267b9b28-20cc-593e-b1f4-2718b0fc3e2f
-- title:
--   Idempotent Lifting: monic q
-- statement:
--   The Idempotent Lifting construction uses the monic q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemLiftOf.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemLiftOf.lean#L10-L12

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_89.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_IdemLiftOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.IdempotentLifting

theorem LateralTheory.E.IdempotentLifting.monic_q : (X ^ 2 - X : ℤ[X]).Monic := by sorry
