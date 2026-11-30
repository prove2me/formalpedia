-- Prove2me | Theorems.hex_32.hex_a5.Thm_FirstPassageLinearTransport_card_periodicMultiplicativeHitBlock
-- name    : FirstPassageLinearTransport.card_periodicMultiplicativeHitBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:54:17.06974+00:00
-- url     : https://prove2.me/theorems/32a5b687-1f92-5fb4-ae07-5f66b96a9148
-- title:
--   First Passage Linear Transport: card periodic Multiplicative Hit Block
-- statement:
--   The First Passage Linear Transport construction uses the card periodic Multiplicative Hit Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/ReciprocalHeightObstruction.lean#L300-L311
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/ReciprocalHeightObstruction.lean#L300-L311

import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
import Definitions.hex_09.hex_32.Def_FirstPassageLinearTransport_ReciprocalHeightObstruction
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators Real
noncomputable section

theorem FirstPassageLinearTransport.card_periodicMultiplicativeHitBlock
    (N t h : ℕ) (u : ℝ) :
    (periodicMultiplicativeHitBlock N t h u).card =
      (t - N) * multiplicativeHitCount u h 1 := by sorry
