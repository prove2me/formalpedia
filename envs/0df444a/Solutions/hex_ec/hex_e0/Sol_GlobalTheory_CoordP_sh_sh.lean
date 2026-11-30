-- Prove2me | solution 1 for GlobalTheory.CoordP.sh_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:11:12.446458+00:00
-- url     : https://prove2.me/submissions/bf3604f2-19f2-429d-9213-73d639577684

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_da.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIdealMulSpanMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.CoordP
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CoordP
theorem _root_.solution (G : HTGroup p) (y : G.C) : sh G (sh G y) = y := G.star_star y
end GlobalTheory.CoordP
