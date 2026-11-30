-- Prove2me | Theorems.hex_1f.hex_22.Thm_GapCVP_ThreeCNFReduction_orGate_allDistinct
-- name    : GapCVP.ThreeCNFReduction.orGate_allDistinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:15.527216+00:00
-- url     : https://prove2.me/theorems/1f220188-37f4-48d7-a7de-25ba2bbc6a95
-- title:
--   GapCVP.ThreeCNFReduction.orGate_allDistinct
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

theorem GapCVP.ThreeCNFReduction.orGate_allDistinct (a b output : Literal)
    (hab : a.1 ≠ b.1)
    (hao : a.1 ≠ output.1)
    (hbo : b.1 ≠ output.1)
    (ha : a.1 ≠ paddingVariable₀)
    (hb : b.1 ≠ paddingVariable₀)
    (ho : output.1 ≠ paddingVariable₀) :
    allDistinct (orGate a b output) := by sorry
