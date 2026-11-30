-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.restMon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:46:52.334219+00:00
-- url     : https://prove2.me/submissions/67d2c4df-a1ba-450b-b1d9-4f83dc612eb0

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Theorems.hex_ad.hex_ae.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RestMon := by
  intro p n' r K _ _ _ _ O _ _ _ _ X mon hmon hmonT
  exact ⟨normDeg r mon, mn_main X D mon hmon hmonT⟩
end Formalism.MainNotions.G.symbolGeneratorData
