-- Prove2me | solution 1 for Formalism.L2.Pj.QAt.quotLocal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T02:28:54.950258+00:00
-- url     : https://prove2.me/submissions/0cbd87aa-cae7-4bc7-9bf2-1475754655a7

import Definitions.hex_9c.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QuotSt
import Definitions.hex_c7.hex_05.Def_Formalism_FilteredPoleLength_LocalDescentLevels_MemSpanBasisFun
import Definitions.hex_af.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QuotLocalOfQuotientLength
import Theorems.hex_a2.hex_b6.Thm_Formalism_L2_Pj_QAt_quotLocal_of_quotientLength
import Theorems.hex_7d.hex_2e.Thm_Formalism_LatticeBaseChangeAlt_quotientLength


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
namespace Formalism.L2.Pj.QAt
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.QuotLocalStatement := by
  exact quotLocal_of_quotientLength Formalism.LatticeBaseChangeAlt.quotientLength
end Formalism.L2.Pj.QAt
