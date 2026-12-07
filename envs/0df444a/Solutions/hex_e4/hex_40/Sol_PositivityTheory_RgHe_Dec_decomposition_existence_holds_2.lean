-- Prove2me | solution 2 for PositivityTheory.RgHe.Dec.decomposition_existence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:49:07.123905+00:00
-- url     : https://prove2.me/submissions/cca3de8a-7e8e-49d5-8e84-62edecbefead

import Definitions.hex_d8.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionUnitaryShift
import Definitions.hex_50.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
import Definitions.hex_00.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionExistenceHolds
import Theorems.hex_08.hex_85.Thm_PositivityTheory_RgHe_Dec_flip_discrete_series_holds
import Theorems.hex_c2.hex_79.Thm_PositivityTheory_RgHe_Dec_decEx2_of
import Theorems.hex_4e.hex_bb.Thm_PositivityTheory_RgHe_Dec_decomposition_le_holds
import Theorems.hex_92.hex_53.Thm_PositivityTheory_RgHe_Dec_flip_decomposition_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution : DecEx2 := decEx2_of decomposition_le_holds flip_discrete_series_holds flip_decomposition_holds
end PositivityTheory.RgHe.Dec
