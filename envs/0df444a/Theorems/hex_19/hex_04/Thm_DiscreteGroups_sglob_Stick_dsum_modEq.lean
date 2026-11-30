-- Prove2me | Theorems.hex_19.hex_04.Thm_DiscreteGroups_sglob_Stick_dsum_modEq
-- name    : DiscreteGroups.sglob.Stick.dsum_modEq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:35:41.606169+00:00
-- url     : https://prove2.me/theorems/1904e966-0ff1-5ab0-a27c-16a1793011dd
-- title:
--   Stick: dsum mod Eq
-- statement:
--   The Stick construction uses the dsum mod Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L45-L49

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

theorem DiscreteGroups.sglob.Stick.dsum_modEq {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : dsum p a ≡ a [MOD p - 1] := by sorry
