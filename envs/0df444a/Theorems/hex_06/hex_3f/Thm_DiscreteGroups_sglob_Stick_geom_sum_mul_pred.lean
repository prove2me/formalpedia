-- Prove2me | Theorems.hex_06.hex_3f.Thm_DiscreteGroups_sglob_Stick_geom_sum_mul_pred
-- name    : DiscreteGroups.sglob.Stick.geom_sum_mul_pred
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:34:43.717593+00:00
-- url     : https://prove2.me/theorems/063f88c4-ce08-51ee-b1b1-fee48ba98d2b
-- title:
--   Stick: geom sum mul pred
-- statement:
--   The Stick construction uses the geom sum mul pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L127-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L127-L137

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

theorem DiscreteGroups.sglob.Stick.geom_sum_mul_pred (p f : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ∑ i ∈ Finset.range f, p ^ i = p ^ f - 1 := by sorry
