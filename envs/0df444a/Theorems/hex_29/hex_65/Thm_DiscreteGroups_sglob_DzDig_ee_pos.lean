-- Prove2me | Theorems.hex_29.hex_65.Thm_DiscreteGroups_sglob_DzDig_ee_pos
-- name    : DiscreteGroups.sglob.DzDig.ee_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:02.482136+00:00
-- url     : https://prove2.me/theorems/29657338-cb84-58db-ab8d-4c6be43691b6
-- title:
--   Dz Dig: ee pos
-- statement:
--   The Dz Dig construction uses the ee pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L17-L22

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

theorem DiscreteGroups.sglob.DzDig.ee_pos {p n : ℕ} (hn : 1 ≤ n) : 0 < ee p n := by sorry
