-- Prove2me | solution 1 for P2M_Formalism_MainNotions_flipOneThree_Pf_lpRingIndep_of__5f402e6837b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:20.238916+00:00
-- url     : https://prove2.me/submissions/c657e2cb-29be-42f2-832d-31502a78bf4f

import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
import Definitions.hex_7d.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_HLepolyTr
import Theorems.hex_dd.hex_d9.Thm_Formalism_MainNotions_flipOneThree_Pf_restHLTransport
import Theorems.hex_61.hex_89.Thm_Formalism_MainNotions_flipOneThree_Pf_lpRingIndep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (h : RestRSIso) : LPRingIndep := lpRingIndep_of h restHLTransport
end Formalism.MainNotions.flipOneThree.Pf
