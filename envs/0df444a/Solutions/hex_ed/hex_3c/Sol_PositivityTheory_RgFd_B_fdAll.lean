-- Prove2me | solution 1 for PositivityTheory.RgFd.B.fdAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:09.629855+00:00
-- url     : https://prove2.me/submissions/55bc94ec-e3d8-48b5-9b6b-44c2c3e4f191

import Definitions.hex_93.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesCoverExists
import Definitions.hex_61.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_FdTopB
import Theorems.hex_b3.hex_d4.Thm_PositivityTheory_RgDs_Hilb_hilbert_space_realisation_holds
import Theorems.hex_cd.hex_b5.Thm_PositivityTheory_RgDs_K_key_identity_holds
import Theorems.hex_3a.hex_39.Thm_PositivityTheory_RgFd_fdAll_of_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgFd PositivityTheory.RgFd.B
open PositivityTheory.RgDs
namespace PositivityTheory.RgFd.B
theorem _root_.solution : FdAll := fdAll_of_key K.key_identity_holds Hilb.hilbert_space_realisation_holds
end PositivityTheory.RgFd.B
