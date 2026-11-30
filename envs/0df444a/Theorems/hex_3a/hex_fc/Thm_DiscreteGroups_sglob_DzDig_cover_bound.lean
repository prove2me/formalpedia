-- Prove2me | Theorems.hex_3a.hex_fc.Thm_DiscreteGroups_sglob_DzDig_cover_bound
-- name    : DiscreteGroups.sglob.DzDig.cover_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:03.805293+00:00
-- url     : https://prove2.me/theorems/3afc1fe1-694b-4b36-953b-1b113ca896fe
-- title:
--   Dz Dig: cover bound
-- statement:
--   The Dz Dig construction uses the cover bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigCover.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigCover.lean#L7-L37

import Mathlib
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover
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

theorem DiscreteGroups.sglob.DzDig.cover_bound (N e D : ℕ) :
    #((range N).filter (fun u => 0 < u * D % N ∧ u * D % N < e)) ≤ e - 1 := by sorry
