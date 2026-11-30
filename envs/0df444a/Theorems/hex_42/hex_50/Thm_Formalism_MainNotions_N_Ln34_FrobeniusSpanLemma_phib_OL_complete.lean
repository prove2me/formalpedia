-- Prove2me | Theorems.hex_42.hex_50.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_OL_complete
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_OL_complete
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:22:15.727221+00:00
-- url     : https://prove2.me/theorems/425004bd-fb0f-5139-9765-4c0db3506a0c
-- title:
--   Frobenius Span Lemma: phib OL complete
-- statement:
--   The Frobenius Span Lemma construction uses the phib OL complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L236-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L236-L249

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_b4.hex_04.Thm_Formalism_MainNotions_LiftingTheory_phib_OL_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_OL_complete {l : ℕ} [Fact l.Prime] (LL : FinExt l) :
    IsAdicComplete (Ideal.span {((l : ℕ) : ↥(OL LL))}) ↥(OL LL) := by sorry
