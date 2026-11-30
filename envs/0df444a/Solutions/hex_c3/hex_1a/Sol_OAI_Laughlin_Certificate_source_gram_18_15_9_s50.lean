-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_gram_18_15_9_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T07:38:58.556461+00:00
-- url     : https://prove2.me/submissions/a1c01481-05e9-4e29-b37e-15b76c23ba34

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Theorems.hex_11.hex_65.Thm_OAI_Laughlin_Certificate_source_gram_18_9_15_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_Symmetry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem Z_symm (D r s : ℕ) : Z D r s = Z D s r := by
  unfold Z
  congr 1
  apply List.map_congr_left
  intro A hA
  dsimp
  ring

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_18_15_9_s50_oai : Z 18 15 9 = (367783416000 : ℚ) := by
  rw [Z_symm]
  exact source_gram_18_9_15_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.source_gram_18_15_9_s50_oai := @OAI.Laughlin.Certificate.source_gram_18_15_9_s50_oai
