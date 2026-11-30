-- Prove2me | solution 1 for PositivityTheory.RgHe3.square_identity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:49:09.333389+00:00
-- url     : https://prove2.me/submissions/cc45fecf-6b60-482a-ab1d-09249f57e92d

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_e3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
import Theorems.hex_0e.hex_13.Thm_PositivityTheory_RgHe3_SquareIdentity_casK_re
import Theorems.hex_6d.hex_0d.Thm_PositivityTheory_RgHe3_SquareIdentity_diff_re
import Theorems.hex_d9.hex_e0.Thm_PositivityTheory_RgHe3_SquareIdentity_cas_symm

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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3
theorem _root_.solution : SqId := by
  intro n ε M _ _ E _ hU x
  exact ⟨SquareIdentity.casK_re hU x, SquareIdentity.diff_re hU x, fun y => SquareIdentity.cas_symm hU x y⟩
end PositivityTheory.RgHe3
