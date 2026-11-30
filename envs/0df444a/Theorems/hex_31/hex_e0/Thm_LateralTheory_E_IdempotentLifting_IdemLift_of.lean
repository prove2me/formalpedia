-- Prove2me | Theorems.hex_31.hex_e0.Thm_LateralTheory_E_IdempotentLifting_IdemLift_of
-- name    : LateralTheory.E.IdempotentLifting.IdemLift_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:44.785071+00:00
-- url     : https://prove2.me/theorems/31e033a0-265e-54f6-8dc3-c3e33ffc8ae3
-- title:
--   Idempotent Lifting: Idem Lift of
-- statement:
--   The Idempotent Lifting construction uses the Idem Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemLiftOf.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemLiftOf.lean#L21-L43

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

theorem LateralTheory.E.IdempotentLifting.IdemLift_of : IdemLift := by sorry
