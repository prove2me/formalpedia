-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Lie.SmChart.lieChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:15:25.559476+00:00
-- url     : https://prove2.me/submissions/58901c3f-9528-44b2-a45c-3cff0764c35f

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Theorems.hex_5a.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_ChartDer_lieChart_of_smooth_chart
import Theorems.hex_3e.hex_08.Thm_PositivityTheory_HtPt_Htat_Lie_lieChart_of_smooth_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open PositivityTheory.HtPt.Htat.Lie
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace PositivityTheory.HtPt.Htat.Lie
namespace SmChart
theorem _root_.solution {R : Type} [CommRing R] {x : Sp R ⟶ S} {f : R} (h : SmChart G x f) : LieChart G x f := by
  obtain ⟨U, V, hU, hV, hUV, hsm, u, hu⟩ := h
  exact lieChart_of_smooth_chart S G R x f U V hU hV hUV hsm u hu
end SmChart
end PositivityTheory.HtPt.Htat.Lie
