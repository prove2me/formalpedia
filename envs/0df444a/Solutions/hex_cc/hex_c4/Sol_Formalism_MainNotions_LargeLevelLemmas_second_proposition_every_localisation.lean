-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.second_proposition_every_localisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:57.379993+00:00
-- url     : https://prove2.me/submissions/466822e8-abd3-49e3-b23f-24ffb534c577

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_ba.hex_ac.Thm_Formalism_MainNotions_LargeLevelLemmas_endomorphism_bound_at_good_points
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_second_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
namespace Formalism.MainNotions.LargeLevelLemmas
theorem _root_.solution {D : D7} (i : D.nd.Loc) : Conclusion2 i :=
  endomorphism_bound_at_good_points (Formalism.MainNotions.TruncatedSeriesCountingIdentities.second_statement D) i
end Formalism.MainNotions.LargeLevelLemmas
