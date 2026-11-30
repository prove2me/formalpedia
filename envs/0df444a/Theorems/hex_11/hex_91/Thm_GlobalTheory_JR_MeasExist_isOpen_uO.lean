-- Prove2me | Theorems.hex_11.hex_91.Thm_GlobalTheory_JR_MeasExist_isOpen_uO
-- name    : GlobalTheory.JR.MeasExist.isOpen_uO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:48:54.769054+00:00
-- url     : https://prove2.me/theorems/11911130-b42e-5fbf-a9f6-4f548727ca88
-- title:
--   Meas Exist: is Open u O
-- statement:
--   The Meas Exist construction uses the is Open u O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactIntMatrix.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactIntMatrix.lean#L54-L56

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

theorem GlobalTheory.JR.MeasExist.isOpen_uO (r : ℕ) (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] [StarRing k] :
    IsOpen (uO r k) := by sorry
