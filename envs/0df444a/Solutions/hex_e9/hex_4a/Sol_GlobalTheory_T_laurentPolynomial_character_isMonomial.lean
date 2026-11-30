-- Prove2me | solution 1 for GlobalTheory.T.laurentPolynomial_character_isMonomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:07:01.947441+00:00
-- url     : https://prove2.me/submissions/bff10055-6c69-428c-ade3-57f2ce08655a

import Mathlib
import Definitions.hex_c1.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LaurentPolynomialCharacterIsMonomial
import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LaurentPolynomialCharacterIsMonomialStatement
import Theorems.hex_4e.hex_98.Thm_GlobalTheory_RegSS_characterMonomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.RegSS.CharacterMonomial := by
  first | exact @GlobalTheory.RegSS.characterMonomial | exact GlobalTheory.RegSS.characterMonomial | (intros; apply GlobalTheory.RegSS.characterMonomial <;> assumption)
end _root_.GlobalTheory.T
