-- Prove2me | Theorems.hex_1a.hex_d1.Thm_DiscreteGroups_sglob_Stick_dsum_compl
-- name    : DiscreteGroups.sglob.Stick.dsum_compl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:20.232576+00:00
-- url     : https://prove2.me/theorems/1ad1d44d-e1dd-4a0b-b58f-f48c37c96cca
-- title:
--   Stick: dsum compl
-- statement:
--   The Stick construction uses the dsum compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L51-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L51-L77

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

theorem DiscreteGroups.sglob.Stick.dsum_compl {p : ℕ} (hp : 2 ≤ p) (f a : ℕ) (ha : a ≤ p ^ f - 1) :
    dsum p a + dsum p (p ^ f - 1 - a) = f * (p - 1) := by sorry
