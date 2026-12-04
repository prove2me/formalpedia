-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_ptY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:17:23.110169+00:00
-- url     : https://prove2.me/submissions/4938a59b-f341-43d2-956a-8203cc553e7a

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_ed.hex_12.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_analyticAt_ptX_ptY
import Theorems.hex_74.hex_fa.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution (hg : IsAnalyticUniformization L.lattice g) :
    Meromorphic fun w ↦ ptY (g w) := fun z ↦ by
  by_cases hz : z ∈ L.lattice
  · obtain ⟨U, V, hU, hV, -, -, hev⟩ := hg.exists_chart hz
    exact (analyticAt_const.meromorphicAt.div hV.meromorphicAt).congr (by
      filter_upwards [hev] with w hw
      exact hw.2.2.symm)
  · exact (hg.analyticAt_ptX_ptY hz).2.meromorphicAt
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
