-- Prove2me | Theorems.hex_23.hex_9c.Thm_GlobalTheory_T_jacquetRallis_fourier_matching_of_weil_field
-- name    : GlobalTheory.T.jacquetRallis_fourier_matching_of_weil_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:20:33.508929+00:00
-- url     : https://prove2.me/theorems/239ca123-b1ce-54b0-aadd-4b930d97c920
-- title:
--   T: jacquet Rallis fourier matching of weil field
-- statement:
--   The T construction uses the jacquet Rallis fourier matching of weil field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisFourierMatchingOfWeilFieldStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisFourierMatchingOfWeilFieldStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchingOfWeilField
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_bd.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisFourierMatchingOfWeilFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquetRallis_fourier_matching_of_weil_field : WeilField → ∀ r, FourierMatch r := by sorry
