-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.decomposition_existence_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:10:55.095364+00:00
-- url     : https://prove2.me/submissions/8047af66-fe79-42c5-a61b-a96cca9f3a1f

import Definitions.hex_d8.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionUnitaryShift
import Definitions.hex_50.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
import Definitions.hex_00.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionExistenceHolds
import Theorems.hex_c2.hex_79.Thm_PositivityTheory_RgHe_Dec_decEx2_of
import Theorems.hex_4e.hex_bb.Thm_PositivityTheory_RgHe_Dec_decomposition_le_holds
import Theorems.hex_92.hex_53.Thm_PositivityTheory_RgHe_Dec_flip_decomposition_holds
import Theorems.hex_08.hex_85.Thm_PositivityTheory_RgHe_Dec_flip_discrete_series_holds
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
theorem solution : DecEx2 := by
  exact decEx2_of decomposition_le_holds flip_discrete_series_holds flip_decomposition_holds
