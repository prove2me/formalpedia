-- Prove2me | Theorems.hex_1d.hex_70.Thm_PositivityTheory_Rg_Cz_J_gelfVal_one_eq
-- name    : PositivityTheory.Rg.Cz.J.gelfVal_one_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:05:06.073529+00:00
-- url     : https://prove2.me/theorems/1d702ed5-7ee4-5011-9636-17d60ab7e73c
-- title:
--   J: gelf Val one eq
-- statement:
--   The J construction uses the gelf Val one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/GelfandValueOne/CasVal.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/GelfandValueOne/CasVal.lean#L15-L29

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_05.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsCentralCharacter
import Definitions.hex_2e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfValTwoEqCvalR
import Definitions.hex_85.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_GelfandValueOne_CasVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J

theorem PositivityTheory.Rg.Cz.J.gelfVal_one_eq {n : ℕ} (χ : Fin n → ℂ) :
    GlobalTheory.Dec.gelfVal χ 1 = ∑ a : Fin n, (χ a + ((n : ℂ) - 1) / 2 - ((n - 1 - (a : ℕ) : ℕ) : ℂ)) := by sorry
