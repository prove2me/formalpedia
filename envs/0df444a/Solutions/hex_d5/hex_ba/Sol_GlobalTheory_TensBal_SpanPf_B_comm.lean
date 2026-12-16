-- Prove2me | solution 1 for GlobalTheory.TensBal.SpanPf.B_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:54:08.049065+00:00
-- url     : https://prove2.me/submissions/4e550b20-7875-4b47-8fe5-cba1dba9bf2e

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_57.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumMemSpanCubicalTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensBal GlobalTheory.TensBal.SpanPf
variable {r : ℕ}
namespace GlobalTheory.TensBal.SpanPf
theorem _root_.solution (u v : Vec r) : B r u v = B r v u := f_comm u v
end GlobalTheory.TensBal.SpanPf
