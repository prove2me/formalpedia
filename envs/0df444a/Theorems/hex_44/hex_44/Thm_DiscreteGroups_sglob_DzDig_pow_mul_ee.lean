-- Prove2me | Theorems.hex_44.hex_44.Thm_DiscreteGroups_sglob_DzDig_pow_mul_ee
-- name    : DiscreteGroups.sglob.DzDig.pow_mul_ee
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:45:18.582116+00:00
-- url     : https://prove2.me/theorems/44447646-33ff-5ea3-895f-d9ad8cc0f9bd
-- title:
--   Dz Dig: pow mul ee
-- statement:
--   The Dz Dig construction uses the pow mul ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L35-L41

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

theorem DiscreteGroups.sglob.DzDig.pow_mul_ee {p n : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    p ^ i * ee p n = ee p n + (p ^ n - 1) * ee p i := by sorry
