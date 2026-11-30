-- Prove2me | Theorems.hex_0d.hex_ce.Thm_DiscreteGroups_sglob_DzDig_mod_shift
-- name    : DiscreteGroups.sglob.DzDig.mod_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:45:17.820834+00:00
-- url     : https://prove2.me/theorems/0dce7f97-46a3-5387-b0da-ad3ed33c39fa
-- title:
--   Dz Dig: mod shift
-- statement:
--   The Dz Dig construction uses the mod shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L43-L50

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset

theorem DiscreteGroups.sglob.DzDig.mod_shift {p n x b : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    p ^ i * ((x + b * ee p n) % (p ^ n - 1)) % (p ^ n - 1)
      = (p ^ i * x % (p ^ n - 1) + b * ee p n) % (p ^ n - 1) := by sorry
