-- Prove2me | solution 1 for Formalism.MainNotions.Ext.finOrdG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:10.196277+00:00
-- url     : https://prove2.me/submissions/7aaad248-c19b-4acf-a1b3-642f549a6b35

import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_e3.hex_8e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PairwiseIndependenceComplementHolds
import Definitions.hex_0d.hex_c4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdAd
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Theorems.hex_f8.hex_03.Thm_finite_order_adelic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : FinOrdG := finite_order_adelic
end Formalism.MainNotions.Ext
