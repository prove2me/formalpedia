-- Prove2me | solution 1 for PI.OrbJet.OrbW.backPl_orbMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:16.897186+00:00
-- url     : https://prove2.me/submissions/3f14a541-2742-41de-9141-77e8dc8419c9

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Theorems.hex_a9.hex_75.Thm_PI_OrbJet_OrbW_natCast_val_add_mul
import Theorems.hex_1b.hex_1e.Thm_PI_OrbJet_OrbW_posPl_eq_orbMap
import Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add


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
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet
namespace PI.OrbJet.OrbW
theorem _root_.solution (D : D7) (p : ℕ) (z : Pl D) (s : ZMod (nP D p)) (e : ℕ) :
    backPl D p (orbMap D p z s) e = orbMap D p z (s - e) := by
  have h := posPl_eq_orbMap D p z (s.val + e * (nP D p - 1))
  rw [natCast_val_add_mul] at h
  show posPl D p (posPl D p z s.val) (e * (nP D p - 1)) = orbMap D p z (s - e)
  rw [posPl_add]
  exact h
end PI.OrbJet.OrbW
