-- Prove2me | Theorems.hex_2c.hex_d6.Thm_FairSelling_ElevenTwelfths_MMS_agent_zero
-- name    : FairSelling.ElevenTwelfths.MMS_agent_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:15:49.789253+00:00
-- url     : https://prove2.me/theorems/2cd6a33a-203b-4671-87e5-cc68400e620f
-- title:
--   Eleven Twelfths: MMS agent zero
-- statement:
--   Agent `0`'s maximin share with selling is `36` (that is, `12` before scaling).
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/ElevenTwelfths.lean#L89-L124
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/ElevenTwelfths.lean#L89-L124

import Mathlib
import Definitions.hex_2c.hex_14.Def_RequestProject_ThreeAgents
import Definitions.hex_32.hex_4c.Def_RequestProject_FeigeNorkin
import Definitions.hex_7b.hex_52.Def_RequestProject_ElevenTwelfths
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ElevenTwelfths
open FeigeNorkin

theorem FairSelling.ElevenTwelfths.MMS_agent_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/12) :
    MMS 3 (instV 0) (instP δ) = 36 := by sorry
