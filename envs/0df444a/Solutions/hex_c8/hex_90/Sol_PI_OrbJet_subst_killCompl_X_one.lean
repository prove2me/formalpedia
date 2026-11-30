-- Prove2me | solution 1 for PI.OrbJet.subst_killCompl_X_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:01.006363+00:00
-- url     : https://prove2.me/submissions/0fd1ae53-30ef-42e6-8f9e-5d268434cd4a

import Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas
import Theorems.hex_6c.hex_2f.Thm_PI_OrbJet_killCompl_X_one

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
theorem _root_.solution (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (z : Pl D)
    {B : ZMod 1 × Fin N0 × Fin N1 → MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p]} (hB : HasSubst B)
    (v : Pl D × Fin N0 × Fin N1) :
    subst B (killCompl (embOne z N0 N1) (X v : MvPowerSeries _ ℂ_[p])) =
      if v.1 = z then B ((0 : ZMod 1), v.2) else 0 := by
  rw [killCompl_X_one]
  split_ifs with h
  · exact MvPowerSeries.subst_X hB _
  · rw [← MvPowerSeries.coe_substAlgHom hB, map_zero]
end PI.OrbJet
