-- Prove2me | Theorems.hex_2d.hex_b7.Thm_LateralTheory_EtaleFoundations_SteenPf_WaPf_d_tau
-- name    : LateralTheory.EtaleFoundations.SteenPf.WaPf.d_tau
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:23.880784+00:00
-- url     : https://prove2.me/theorems/2db77d91-bbb3-5ebe-a40a-06842e8131b6
-- title:
--   Wa Pf: d tau
-- statement:
--   The Wa Pf construction uses the d tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L52-L56

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf LateralTheory.EtaleFoundations.SteenPf.WaPf

theorem LateralTheory.EtaleFoundations.SteenPf.WaPf.d_tau {N : ℕ} (c : Pr N →₀ ℤ) : Pr.d N (tau N c) = tau N (Pr.d N c) := by sorry
