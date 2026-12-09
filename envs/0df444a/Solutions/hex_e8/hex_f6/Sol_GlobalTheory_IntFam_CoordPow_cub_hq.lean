-- Prove2me | solution 1 for GlobalTheory.IntFam.CoordPow.cub_hq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:10.095733+00:00
-- url     : https://prove2.me/submissions/7e2e1727-fcb4-4aaa-8b43-49f69421e1f7

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_84.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplierPowerUnitConstant
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam
noncomputable section
open GlobalTheory GlobalTheory.IntFam GlobalTheory.IntFam.CoordPow
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
omit [IsLocalRing R]
namespace GlobalTheory.IntFam.CoordPow
theorem _root_.solution (D : DegPre R) (a a' b : D.X) (I : thK) :
    ((lift (D.c a) (lift (D.c a') (D.c b))).left ≫ thφ D.P.A (x3 D.P.A) I) ≫ D.P.A.hom = 𝟙 _ := by
  show ((lift (D.c a) (lift (D.c a') (D.c b))).left ≫ (psum D.P.A (x3 D.P.A) I.down).left) ≫ D.P.A.hom = _
  rw [← Over.comp_left, Over.w]; rfl
end GlobalTheory.IntFam.CoordPow
