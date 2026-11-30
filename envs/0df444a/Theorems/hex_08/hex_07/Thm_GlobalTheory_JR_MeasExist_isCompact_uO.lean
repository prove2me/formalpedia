-- Prove2me | Theorems.hex_08.hex_07.Thm_GlobalTheory_JR_MeasExist_isCompact_uO
-- name    : GlobalTheory.JR.MeasExist.isCompact_uO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:10:02.191993+00:00
-- url     : https://prove2.me/theorems/080704d4-1029-5c13-af3a-6fd5bc447ea7
-- title:
--   Meas Exist: is Compact u O
-- statement:
--   The Meas Exist construction uses the is Compact u O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactIntMatrix.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactIntMatrix.lean#L58-L61

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.MeasExist

theorem GlobalTheory.JR.MeasExist.isCompact_uO (r : ℕ) (k : Type) [NontriviallyNormedField k] [LocallyCompactSpace k] [StarRing k]
    [ContinuousStar k] : IsCompact (uO r k) := by sorry
