-- Prove2me | solution 1 for PI.OrbJet.AO.cc_psubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:40:56.113435+00:00
-- url     : https://prove2.me/submissions/1b6bfbe4-a5ca-43be-b9ef-8ab6bb4a78ad

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries
variable (p : ℕ) [Fact p.Prime]
variable {τ : Type*}
namespace PI.OrbJet.AO
theorem _root_.solution (g : MvPowerSeries τ ℂ_[p]) (hg : constantCoeff g = 0) (f : PowerSeries ℂ_[p])
    (hf : PowerSeries.constantCoeff f = 0) : constantCoeff (PowerSeries.subst g f) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero hg f hf
end PI.OrbJet.AO
