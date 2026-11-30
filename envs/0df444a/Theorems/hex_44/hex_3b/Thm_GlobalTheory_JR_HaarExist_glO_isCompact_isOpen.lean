-- Prove2me | Theorems.hex_44.hex_3b.Thm_GlobalTheory_JR_HaarExist_glO_isCompact_isOpen
-- name    : GlobalTheory.JR.HaarExist.glO_isCompact_isOpen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T17:31:05.403805+00:00
-- url     : https://prove2.me/theorems/443b8241-d82a-4240-bb3b-3c4f7d2edfce
-- title:
--   Haar Exist: gl O is Compact is Open
-- statement:
--   The Haar Exist construction uses the gl O is Compact is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyJacquetRallisHaarMeasuresForallSize.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyJacquetRallisHaarMeasuresForallSize.lean#L30-L42

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_fe.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyJacquetRallisHaarMeasuresForallSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.HaarExist
variable (r : ℕ)

theorem GlobalTheory.JR.HaarExist.glO_isCompact_isOpen (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [LocallyCompactSpace K] :
    IsCompact (glO r K) ∧ IsOpen (glO r K) ∧ (glO r K).Nonempty := by sorry
