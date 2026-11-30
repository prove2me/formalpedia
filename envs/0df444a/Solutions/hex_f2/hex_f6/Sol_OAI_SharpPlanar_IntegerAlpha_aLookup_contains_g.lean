-- Prove2me | solution 1 for OAI.SharpPlanar.IntegerAlpha.aLookup_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T23:01:05.001046+00:00
-- url     : https://prove2.me/submissions/2350bcf6-8601-484b-b4cb-e4b988840adf

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Theorems.hex_05.hex_e8.Thm_OAI_SharpPlanar_IntegerAlpha_aTable_contains_g
import Theorems.hex_c9.hex_7a.Thm_OAI_SharpPlanar_IntegerBasis_basisAlpha_mod_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_BasisIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerAlpha
open IntegerIntervals IntegerBasis
lemma aLookup_contains_g_oai (n : ℕ) (j : Fin 6) : (aLookup n j).Contains (basisAlpha n j.val) := by
  simpa only [aLookup,basisAlpha_mod_g] using aTable_contains_g ⟨n%12,by omega⟩ j
end SharpPlanar.IntegerAlpha

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.IntegerAlpha.aLookup_contains_g_oai := @OAI.SharpPlanar.IntegerAlpha.aLookup_contains_g_oai
