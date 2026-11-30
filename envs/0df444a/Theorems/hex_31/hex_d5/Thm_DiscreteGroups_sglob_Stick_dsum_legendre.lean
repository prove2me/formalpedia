-- Prove2me | Theorems.hex_31.hex_d5.Thm_DiscreteGroups_sglob_Stick_dsum_legendre
-- name    : DiscreteGroups.sglob.Stick.dsum_legendre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:34:34.493617+00:00
-- url     : https://prove2.me/theorems/31d502d7-38df-43e3-bc28-47236c7183cf
-- title:
--   Stick: dsum legendre
-- statement:
--   The Stick construction uses the dsum legendre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L16-L43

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

theorem DiscreteGroups.sglob.Stick.dsum_legendre {p : ℕ} (hp : 2 ≤ p) (f : ℕ) : ∀ a : ℕ, a < p ^ f →
    (p - 1) * ∑ j ∈ Finset.range f, a / p ^ (j + 1) + dsum p a = a := by sorry
