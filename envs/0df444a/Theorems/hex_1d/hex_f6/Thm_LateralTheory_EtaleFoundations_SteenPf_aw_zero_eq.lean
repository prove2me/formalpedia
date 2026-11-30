-- Prove2me | Theorems.hex_1d.hex_f6.Thm_LateralTheory_EtaleFoundations_SteenPf_aw_zero_eq
-- name    : LateralTheory.EtaleFoundations.SteenPf.aw_zero_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:24:22.658895+00:00
-- url     : https://prove2.me/theorems/1df600d8-2e36-5434-ac4a-133b578242c2
-- title:
--   Steen Pf: aw zero eq
-- statement:
--   The Steen Pf construction uses the aw zero eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L68-L69

import Definitions.hex_83.hex_82.Def_Development_EtaleCohomology_TateTwists_PrismAlexanderWhitneySwapChainHomotopy
import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf

theorem LateralTheory.EtaleFoundations.SteenPf.aw_zero_eq : Pr.aw 0 = Pr.wa 0 := by sorry
