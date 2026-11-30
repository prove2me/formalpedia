-- Prove2me | Theorems.hex_2f.hex_43.Thm_GlobalTheory_VeryAmpleCharts_gs_move
-- name    : GlobalTheory.VeryAmpleCharts.gs_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:17.397028+00:00
-- url     : https://prove2.me/theorems/2f438b20-911d-4193-9fd5-08898cf36d89
-- title:
--   Very Ample Charts: gs move
-- statement:
--   The Very Ample Charts construction uses the gs move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/AppLESurjective.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/AppLESurjective.lean#L37-L39

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {X Y : Scheme.{0}} (L : LB X) (N : ℕ) {u : Y ⟶ X} {ψ : X ⟶ Y} (hψ : ψ ≫ u = 𝟙 X)

theorem GlobalTheory.VeryAmpleCharts.gs_move (s : (tens L N u).Sec) (J : PUnit → L.ι) (y : X) (hy : y ∈ (lbPow L N).U J) :
    gs (𝟙 X) y _ ((move L N hψ s).f J) = gs ψ y _ (s.f (fun _ => J PUnit.unit)) := by sorry
