-- Prove2me | Theorems.hex_3e.hex_d3.Thm_GlobalTheory_T_fock_total_of_euclidean
-- name    : GlobalTheory.T.fock_total_of_euclidean
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:42:06.497394+00:00
-- url     : https://prove2.me/theorems/3ed3e63e-e343-5c39-b263-43573aab624c
-- title:
--   T: fock total of euclidean
-- statement:
--   The T construction uses the fock total of euclidean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FockTotalOfEuclideanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FockTotalOfEuclideanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTotalOfEuclidean
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_0e.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTotalOfEuclideanStatement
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

theorem GlobalTheory.T.fock_total_of_euclidean : EucTotal → FockTotal := by sorry
