-- Prove2me | solution 1 for GlobalTheory.LevelSplit.splitsIn_level_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:13:57.626128+00:00
-- url     : https://prove2.me/submissions/b0367255-d13c-4736-947c-97950a92859b

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_9b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitsInLevelPrime
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_HalfGen_factors_of_ncard_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.LevelSplit
namespace GlobalTheory.LevelSplit
theorem _root_.solution : ∀ (D : D7) (i : Fin 2), SplitsIn D.host.E (D.host.g i) := fun D i =>
  GlobalTheory.HalfGen.factors_of_ncard_places D.host.E (D.host.g i) (D.host.g_prime i) (D.nd.g_split i)
end GlobalTheory.LevelSplit
