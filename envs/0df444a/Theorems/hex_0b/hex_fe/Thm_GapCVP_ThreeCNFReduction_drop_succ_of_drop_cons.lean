-- Prove2me | Theorems.hex_0b.hex_fe.Thm_GapCVP_ThreeCNFReduction_drop_succ_of_drop_cons
-- name    : GapCVP.ThreeCNFReduction.drop_succ_of_drop_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:16.962274+00:00
-- url     : https://prove2.me/theorems/0bfe07ff-160d-4184-b654-2603b919eec5
-- title:
--   GapCVP.ThreeCNFReduction.drop_succ_of_drop_cons
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | GapCVP | external Lean 4.33.1 validation; bundle SHA256 48b1efd821d2a3e34fadc0f98ff0604b418a7647736e5b368a2e5f6364a2fcb0

import Mathlib
import Definitions.hex_d0.hex_ab.Def_GapCVP
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open StateTransition (EvalsToInTime)
open GapCVP
open GapCVP.TraceGolf (oneStep rebound)
open GapCVP.ThreeCNFReduction
open GapCVP.CL

theorem GapCVP.ThreeCNFReduction.drop_succ_of_drop_cons {α : Type}
    (literals : List α) (prefixIndex : ℕ)
    (literal : α) (remaining : List α)
    (hdrop : literals.drop prefixIndex = literal :: remaining) :
    literals.drop (prefixIndex + 1) = remaining := by sorry
