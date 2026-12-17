-- Prove2me | solution 1 for PositivityTheory.RgFd.B.formalDegreeCompactDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:00.163109+00:00
-- url     : https://prove2.me/submissions/a0c1ede1-7314-48fb-891c-382102610156

import Definitions.hex_93.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesCoverExists
import Definitions.hex_61.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_FdTopB
import Theorems.hex_ed.hex_3c.Thm_PositivityTheory_RgFd_B_fdAll
import Theorems.hex_0f.hex_44.Thm_PositivityTheory_RgFd_realMetaplectic_of_forall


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
theorem _root_.solution : GlobalTheory.Published.FormalDegreeCompactDual := realMetaplectic_of_forall fdAll
end PositivityTheory.RgFd.B
