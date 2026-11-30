-- Prove2me | solution 1 for PI.OrbJet.AU.mono_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:37:51.883651+00:00
-- url     : https://prove2.me/submissions/773caa5d-b622-416c-9f23-ce5edb8fca09

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Theorems.hex_43.hex_0b.Thm_PI_OrbJet_AU_prod_monomial_one
import Theorems.hex_e6.hex_c5.Thm_PI_OrbJet_AU_sum_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution {γ : Type} {R : Finset (Pl D)} (hR : IsReps D p R) (m : Pl D × γ →₀ ℕ) :
    (monomial m (1 : ℂ_[p]) : MvPowerSeries (Pl D × γ) ℂ_[p]) =
      ∏ r ∈ R, rename (pE D p r γ) (monomial (resM D p r m) 1) := by
  conv_lhs => rw [← sum_resM D p hR m]
  rw [← prod_monomial_one]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [MvPowerSeries.rename_monomial]
end PI.OrbJet.AU
