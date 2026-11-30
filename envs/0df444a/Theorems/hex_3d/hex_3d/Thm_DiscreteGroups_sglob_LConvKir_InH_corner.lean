-- Prove2me | Theorems.hex_3d.hex_3d.Thm_DiscreteGroups_sglob_LConvKir_InH_corner
-- name    : DiscreteGroups.sglob.LConvKir.InH_corner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:32:23.250349+00:00
-- url     : https://prove2.me/theorems/3d3d0d12-740b-5fc6-8c99-b5bbeb0cb0a5
-- title:
--   LConv Kir: In H corner
-- statement:
--   The LConv Kir construction uses the In H corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InHCorner.lean#L78-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InHCorner.lean#L78-L92

import Mathlib
import Definitions.hex_3d.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirA
import Definitions.hex_bc.hex_65.Def_Development_DiscreteGroups_GlobalIrreducibility_InHCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConvKir.InH_corner (g : GL (Fin m) k) : InH m (corner g) := by sorry
