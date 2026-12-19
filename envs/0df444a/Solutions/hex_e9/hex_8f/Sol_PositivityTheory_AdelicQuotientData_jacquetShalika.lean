-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.jacquetShalika
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T04:06:18.54219+00:00
-- url     : https://prove2.me/submissions/7f5c03cd-f9eb-47f1-8215-e742fa77ec36

import Definitions.hex_1a.hex_7d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_RsPoleOfInputs
import Definitions.hex_cd.hex_f7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConvergenceEntriesGeneralLinearHolds
import Definitions.hex_c4.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_JacquetShalikaBound
import Definitions.hex_4e.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyAll
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_JacquetShalikaRigidity
import Theorems.hex_73.hex_f2.Thm_PositivityTheory_AdelicQuotientData_jacquetShalikaRigidity
import Theorems.hex_bb.hex_63.Thm_PositivityTheory_JacquetShalikaLocal_jacquetShalikaBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.RgJS
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : GlobalTheory.Published.JacquetShalika := ⟨jacquetShalikaRigidity, JacquetShalikaLocal.jacquetShalikaBound⟩
end PositivityTheory.AdelicQuotientData
