-- Prove2me | solution 1 for GlobalTheory.T.isPreconnected_complexPoints_open_variety
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:13:17.422213+00:00
-- url     : https://prove2.me/submissions/2ab9cc56-719d-4205-8a42-cabfe52d54f1

import Mathlib
import Definitions.hex_8b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedComplexPointsOpenVariety
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_8d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedComplexPointsOpenVarietyStatement
import Theorems.hex_96.hex_6e.Thm_GlobalTheory_CxConn_isPreconnected_ptsIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (B : GlobalTheory.ProjVar.Var F) (e : F →+* ℂ) (W : B.X.Opens), IsPreconnected (GlobalTheory.CxPts.ptsIn B.str e W) := by
  first | exact @GlobalTheory.CxConn.isPreconnected_ptsIn | exact GlobalTheory.CxConn.isPreconnected_ptsIn | (intros; apply GlobalTheory.CxConn.isPreconnected_ptsIn <;> assumption)
end _root_.GlobalTheory.T
