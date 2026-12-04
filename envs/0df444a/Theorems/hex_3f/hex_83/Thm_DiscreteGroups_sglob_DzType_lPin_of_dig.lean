-- Prove2me | Theorems.hex_3f.hex_83.Thm_DiscreteGroups_sglob_DzType_lPin_of_dig
-- name    : DiscreteGroups.sglob.DzType.lPin_of_dig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:32:57.107587+00:00
-- url     : https://prove2.me/theorems/3f834379-22f0-5f64-9f70-1649ca6b155f
-- title:
--   Dz Type: l Pin of dig
-- statement:
--   The Dz Type construction uses the l Pin of dig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinFinal.lean#L14-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinFinal.lean#L14-L99

import Mathlib
import Definitions.hex_a6.hex_78.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinB
import Definitions.hex_46.hex_b9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigDef
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_07.hex_20.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
open NumberField IsDedekindDomain

theorem DiscreteGroups.sglob.DzType.lPin_of_dig (hD : Dig) : LPin := by sorry
