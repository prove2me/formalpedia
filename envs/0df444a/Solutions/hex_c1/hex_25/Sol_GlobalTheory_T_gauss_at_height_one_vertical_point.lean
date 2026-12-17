-- Prove2me | solution 1 for GlobalTheory.T.gauss_at_height_one_vertical_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:44:13.193231+00:00
-- url     : https://prove2.me/submissions/8097645f-d473-474d-8165-036e2daa8c33

import Mathlib
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPoint
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_0c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPointStatement
import Theorems.hex_9a.hex_61.Thm_GlobalTheory_Desc_gaussAt_chart_of_height_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (σ : Setup) (p : Sp σ.R) (z : (σ.C p).G.left), p.asIdeal.height = 1 → Vert (σ.C p).G.hom (σ.ρ p σ.f) z → GaussAt (GlobalTheory.Desc.cst (σ.C p).G.hom) (maximalIdeal (σ.C p).R) (σ.θ p) (σ.W p) (regSet z) := by
  first | exact @GlobalTheory.Desc.gaussAt_chart_of_height_one | exact GlobalTheory.Desc.gaussAt_chart_of_height_one | (intros; apply GlobalTheory.Desc.gaussAt_chart_of_height_one <;> assumption)
end _root_.GlobalTheory.T
