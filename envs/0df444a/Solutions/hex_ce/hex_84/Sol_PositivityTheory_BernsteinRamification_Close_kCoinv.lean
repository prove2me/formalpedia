-- Prove2me | solution 1 for PositivityTheory.BernsteinRamification.Close.kCoinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:56:27.229481+00:00
-- url     : https://prove2.me/submissions/c262e961-0df5-48e9-8124-4e19393af07b

import Definitions.hex_e9.hex_d5.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_RamifiedMultiplicityOneOfGeometricFiltration
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
import Theorems.hex_aa.hex_86.Thm_PositivityTheory_BernsteinRamification_kCoinv_of_geo
import Theorems.hex_3e.hex_bb.Thm_PositivityTheory_Geo_geometricLemmaFiltration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.BernsteinRamification PositivityTheory.BernsteinRamification.Close
namespace PositivityTheory.BernsteinRamification.Close
theorem _root_.solution (hD : PositivityTheory.KCo.DictSt) : GlobalTheory.ThK.KCoinv :=
  PositivityTheory.BernsteinRamification.kCoinv_of_geo PositivityTheory.Geo.geometricLemmaFiltration hD
end PositivityTheory.BernsteinRamification.Close
