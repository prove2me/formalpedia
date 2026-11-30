-- Prove2me | Theorems.hex_0f.hex_f9.Thm_GlobalTheory_LoopC_GramSize_det_lo_mul
-- name    : GlobalTheory.LoopC.GramSize.det_lo_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:54:23.329825+00:00
-- url     : https://prove2.me/theorems/0ff922ca-02fe-59ba-a225-0d23722624d0
-- title:
--   Gram Size: det lo mul
-- statement:
--   The Gram Size construction uses the det lo mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L49-L56

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.LoopC.GramSize.det_lo_mul {L : Matrix (Fin N) (Fin N) K} (h : IsLoUni L) (W : Matrix (Fin N) (Fin N) K)
    (hn : n ≤ N) (J : Fin n → Fin N) :
    ((L * W).submatrix (Fin.castLE hn) J).det = (W.submatrix (Fin.castLE hn) J).det := by sorry
