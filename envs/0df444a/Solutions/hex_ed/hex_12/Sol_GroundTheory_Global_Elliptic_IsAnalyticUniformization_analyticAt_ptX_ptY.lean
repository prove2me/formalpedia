-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.analyticAt_ptX_ptY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:52:49.328273+00:00
-- url     : https://prove2.me/submissions/77807c84-f8d2-43fe-8a38-8f9db1fac742

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification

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
theorem _root_.solution (hg : IsAnalyticUniformization L.lattice g)
    {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (fun w ↦ ptX (g w)) z ∧ AnalyticAt ℂ (fun w ↦ ptY (g w)) z := by
  obtain ⟨X, Y, hX, hY, hev⟩ := hg.analyticAt_affine z (fun h ↦ hz ((hg.map_eq_zero_iff z).1 h))
  refine ⟨hX.congr ?_, hY.congr ?_⟩ <;> filter_upwards [hev] with w ⟨h, e⟩ <;> rw [e] <;> rfl
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
