-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.eventually_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:42.673689+00:00
-- url     : https://prove2.me/submissions/df07d873-d9bf-4a91-bd50-0836704e02ad

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_a6.hex_dd.Thm_GroundTheory_Global_Elliptic_exists_eq_some_ptX_ptY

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
    ∀ᶠ z in codiscrete ℂ, (weierstrassCurve L').toAffine.Equation (ptX (g z)) (ptY (g z)) := by
  filter_upwards [eventually_notMem_lattice L] with z hz
  obtain ⟨h, -⟩ := exists_eq_some_ptX_ptY (fun h0 ↦ hz ((hg.map_eq_zero_iff z).1 h0))
  exact h.1
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
