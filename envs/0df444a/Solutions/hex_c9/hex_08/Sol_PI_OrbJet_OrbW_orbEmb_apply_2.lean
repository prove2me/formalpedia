-- Prove2me | solution 2 for PI.OrbJet.OrbW.orbEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:38.705489+00:00
-- url     : https://prove2.me/submissions/aa765c72-5000-410a-94a7-62d410d30c2d

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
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
theorem solution (D : D7) (p : ℕ) (z : Pl D) (β : Type) (v : ZMod (nP D p) × β) :
    orbEmb D p z β v = (orbMap D p z v.1, v.2) := by 
  rfl
