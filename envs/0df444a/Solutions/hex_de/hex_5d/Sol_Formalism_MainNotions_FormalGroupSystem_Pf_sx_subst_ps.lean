-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_subst_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:29:12.057406+00:00
-- url     : https://prove2.me/submissions/d0326937-4d41-4c1b-9c52-8be8fb6f1536

import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_36.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpParamOfEquivZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {σ τ : Type} {a : σ → MvPowerSeries τ (K0 p)} (ha : MvPowerSeries.HasSubst a)
    {g : MvPowerSeries σ (K0 p)} (hg : MvPowerSeries.constantCoeff g = 0) (f : PowerSeries (K0 p)) :
    MvPowerSeries.subst a (PowerSeries.subst g f) = PowerSeries.subst (MvPowerSeries.subst a g) f :=
  MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg).const ha f
end Formalism.MainNotions.FormalGroupSystem.Pf
