-- Prove2me | Theorems.hex_1e.hex_1b.Thm_DiscreteGroups_sglob_DzDig_pow_le_two_pow
-- name    : DiscreteGroups.sglob.DzDig.pow_le_two_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:03.606729+00:00
-- url     : https://prove2.me/theorems/1e1b5739-a8a1-43aa-aefa-d5d086f2f6ae
-- title:
--   Dz Dig: pow le two pow
-- statement:
--   The Dz Dig construction uses the pow le two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L76-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L76-L88

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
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

theorem DiscreteGroups.sglob.DzDig.pow_le_two_pow {p n : ℕ} (hn : 1 ≤ n) (h16 : 16 * n ^ 2 < p) : p ^ (2 * n) ≤ 2 ^ p := by sorry
