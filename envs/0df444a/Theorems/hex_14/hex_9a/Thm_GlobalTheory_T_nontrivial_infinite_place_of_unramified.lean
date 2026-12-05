-- Prove2me | Theorems.hex_14.hex_9a.Thm_GlobalTheory_T_nontrivial_infinite_place_of_unramified
-- name    : GlobalTheory.T.nontrivial_infinite_place_of_unramified
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:37:23.926219+00:00
-- url     : https://prove2.me/theorems/149a6e39-6aec-5e57-a30f-9b2c8b1e84df
-- title:
--   T: nontrivial infinite place of unramified
-- statement:
--   The T construction uses the nontrivial infinite place of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramifiedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramifiedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramified
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_3d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nontrivial_infinite_place_of_unramified : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → Nontrivial (InfinitePlace E) := by sorry
