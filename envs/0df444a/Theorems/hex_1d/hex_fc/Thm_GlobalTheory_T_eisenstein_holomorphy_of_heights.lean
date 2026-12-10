-- Prove2me | Theorems.hex_1d.hex_fc.Thm_GlobalTheory_T_eisenstein_holomorphy_of_heights
-- name    : GlobalTheory.T.eisenstein_holomorphy_of_heights
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:17:46.660166+00:00
-- url     : https://prove2.me/theorems/1dfc0e12-2617-5d86-bb51-bd81d07821d2
-- title:
--   T: eisenstein holomorphy of heights
-- statement:
--   The T construction uses the eisenstein holomorphy of heights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHolomorphyOfHeightsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHolomorphyOfHeightsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ba.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHolomorphyOfHeights
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_2b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHolomorphyOfHeightsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eisenstein_holomorphy_of_heights : HtExist → EisHol := by sorry
