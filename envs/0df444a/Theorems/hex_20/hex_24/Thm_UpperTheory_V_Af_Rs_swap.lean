-- Prove2me | Theorems.hex_20.hex_24.Thm_UpperTheory_V_Af_Rs_swap
-- name    : UpperTheory.V.Af.Rs.swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:43.335176+00:00
-- url     : https://prove2.me/theorems/2024f562-8f36-5dff-ac5d-86a57ddea3fc
-- title:
--   Rs: swap
-- statement:
--   The Rs construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/HalfLeIm.lean#L57-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/HalfLeIm.lean#L57-L91

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
import Definitions.hex_4a.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_HalfLeIm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open UpperHalfPlane hiding I
open UpperTheory.V.Af.Rs

theorem UpperTheory.V.Af.Rs.swap :
    UpperTheory.V.Af.Rs.FdFin → UpperTheory.V.Af.Rs.KerBd → UpperTheory.V.Af.Rs.WTop → UpperTheory.V.Af.Rs.Swap := by sorry
