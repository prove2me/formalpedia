-- Prove2me | solution 1 for PI.OrbJet.coeff_jetLogG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:58.234812+00:00
-- url     : https://prove2.me/submissions/eb9f9ddd-aa0a-4a89-83af-a61f39c00bad

import Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas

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
open PI PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open MvPowerSeries PI.OrbShared
variable {D : D7}
namespace PI.OrbJet
theorem _root_.solution (p : ℕ) [Fact p.Prime] (d : ℕ) {β : Type*} (v : ZMod d × β) (m : ZMod d × β →₀ ℕ) :
    coeff m (jetLogG p d v) = ∑ e ∈ Finset.range (JetTdeg m + 1),
      if m = Finsupp.single (v.1 - 2 * (e : ZMod d), v.2) ((p ^ 2) ^ e) then (((p : ℂ_[p]) ^ e)⁻¹) else 0 := rfl
end PI.OrbJet
