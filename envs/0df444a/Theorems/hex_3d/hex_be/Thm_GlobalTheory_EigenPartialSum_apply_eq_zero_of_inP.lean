-- Prove2me | Theorems.hex_3d.hex_be.Thm_GlobalTheory_EigenPartialSum_apply_eq_zero_of_inP
-- name    : GlobalTheory.EigenPartialSum.apply_eq_zero_of_inP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:59.829271+00:00
-- url     : https://prove2.me/theorems/3dbe0fce-fa19-4ef4-8c5a-ec38f2cd5675
-- title:
--   Eigen Partial Sum: apply eq zero of in P
-- statement:
--   The Eigen Partial Sum construction uses the apply eq zero of in P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L44-L50

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum

theorem GlobalTheory.EigenPartialSum.apply_eq_zero_of_inP {n : ℕ} {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ}
    (h : inP ε Y) (a b : Fin n) (hab : ε a = ε b) : Y a b = 0 := by sorry
