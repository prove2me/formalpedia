-- Prove2me | solution 1 for GlobalTheory.IntChartCheck.isIntPS_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:27.092746+00:00
-- url     : https://prove2.me/submissions/9db24e27-5977-4a0b-a2bd-d4deba508521

import Mathlib
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FlatGenInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntChartCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IntChartCheck
theorem _root_.solution (T : CDVR) {n d : ℕ} (f : Germ.PS T.Fr n d) :
    IsIntPS T f ↔ ∃ g : Germ.PS T.V n d, f = MvPowerSeries.map (algebraMap T.V T.Fr) g := by
  constructor
  · intro h
    choose a ha using h
    exact ⟨a, MvPowerSeries.ext fun e => (ha e).symm.trans (MvPowerSeries.coeff_map _ _ _).symm⟩
  · rintro ⟨g, rfl⟩ e
    exact ⟨MvPowerSeries.coeff e g, (MvPowerSeries.coeff_map _ _ _).symm⟩
end GlobalTheory.IntChartCheck
