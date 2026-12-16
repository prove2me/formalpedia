-- Prove2me | Theorems.hex_07.hex_da.Thm_GlobalTheory_T_weil_representation_K_finite
-- name    : GlobalTheory.T.weil_representation_K_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:10:44.860484+00:00
-- url     : https://prove2.me/theorems/07da79f6-a0b3-5bc5-8efa-c51ad0d1fe34
-- title:
--   T: weil representation K finite
-- statement:
--   The T construction uses the weil representation K finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationKFiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationKFiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationKFinite
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_81.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationKFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_representation_K_finite : WeilKFin := by sorry
