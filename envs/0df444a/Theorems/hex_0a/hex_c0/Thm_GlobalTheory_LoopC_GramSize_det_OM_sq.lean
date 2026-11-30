-- Prove2me | Theorems.hex_0a.hex_c0.Thm_GlobalTheory_LoopC_GramSize_det_OM_sq
-- name    : GlobalTheory.LoopC.GramSize.det_OM_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:14.065066+00:00
-- url     : https://prove2.me/theorems/0ac09a5a-ed8b-536c-8fe1-9f5e3b1bb95d
-- title:
--   Gram Size: det OM sq
-- statement:
--   The Gram Size construction uses the det OM sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L91-L100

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

theorem GlobalTheory.LoopC.GramSize.det_OM_sq {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (I J : Fin n → Fin (r + 1)) :
    ((ZhatOM Z).submatrix I J).det ^ 2 = (Z.submatrix I J).det ^ 2 := by sorry
