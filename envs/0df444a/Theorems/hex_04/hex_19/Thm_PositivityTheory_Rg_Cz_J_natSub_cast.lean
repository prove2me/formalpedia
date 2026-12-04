-- Prove2me | Theorems.hex_04.hex_19.Thm_PositivityTheory_Rg_Cz_J_natSub_cast
-- name    : PositivityTheory.Rg.Cz.J.natSub_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:04:55.548597+00:00
-- url     : https://prove2.me/theorems/0419f47d-624b-5491-9270-e7b27ef458e6
-- title:
--   J: nat Sub cast
-- statement:
--   The J construction uses the nat Sub cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/GelfandValueOne/CasVal.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/GelfandValueOne/CasVal.lean#L9-L13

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

theorem PositivityTheory.Rg.Cz.J.natSub_cast {n : ℕ} (k : Fin n) : ((n - 1 - (k : ℕ) : ℕ) : ℂ) = (n : ℂ) - 1 - ((k : ℕ) : ℂ) := by sorry
