-- Prove2me | Theorems.hex_02.hex_d9.Thm_GlobalTheory_LieRead_StepLetters_idx_uniq
-- name    : GlobalTheory.LieRead.StepLetters.idx_uniq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:53:45.463424+00:00
-- url     : https://prove2.me/theorems/02d9b770-eb19-51f6-a87e-98e1edebc157
-- title:
--   Step Letters: idx uniq
-- statement:
--   The Step Letters construction uses the idx uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeStepCoordinateVectors.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeStepCoordinateVectors.lean#L13-L18

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeStepCoordinateVectors
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
open GlobalTheory GlobalTheory.LieRead GlobalTheory.LieRead.StepLetters

theorem GlobalTheory.LieRead.StepLetters.idx_uniq {α : Type} {L : List α} (hL : L.Nodup) {k k' : ℕ} {x : α} (h : L[k]? = some x)
    (h' : L[k']? = some x) : k = k' := by sorry
