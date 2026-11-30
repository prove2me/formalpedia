-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restCountUp_of_STop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:27.367311+00:00
-- url     : https://prove2.me/submissions/feea8394-e431-4835-8fea-187053c2390b

import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
import Theorems.hex_c1.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_restFirstRows_of
import Theorems.hex_66.hex_f0.Thm_Formalism_MainNotions_ColumnSystems_Pf_restCountUp_of_rows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) (hNB : NumBranchAt) (h : RestSTopRows) : RestCountUp := restCountUp_of_rows hCD hNB (restFirstRows_of h)
end Formalism.MainNotions.ColumnSystems.Pf
