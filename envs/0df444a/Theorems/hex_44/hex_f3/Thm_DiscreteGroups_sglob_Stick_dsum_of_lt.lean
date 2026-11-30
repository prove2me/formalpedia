-- Prove2me | Theorems.hex_44.hex_f3.Thm_DiscreteGroups_sglob_Stick_dsum_of_lt
-- name    : DiscreteGroups.sglob.Stick.dsum_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:34:44.838328+00:00
-- url     : https://prove2.me/theorems/44f343cd-6eb2-5b41-bc9c-063003ae8092
-- title:
--   Stick: dsum of lt
-- statement:
--   The Stick construction uses the dsum of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L13-L14

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick

theorem DiscreteGroups.sglob.Stick.dsum_of_lt {p a : ℕ} (hp : 2 ≤ p) (ha : a < p) : dsum p a = a := by sorry
