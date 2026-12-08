-- Prove2me | solution 3 for PI.OrbJet.OrbW.orbEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:31.971706+00:00
-- url     : https://prove2.me/submissions/1daa3838-a0ca-41be-93d4-02ace53fcb3d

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold orbEmb; try unfold orbMap; first | rfl | simp_all | ring | omega | grind | aesop)
