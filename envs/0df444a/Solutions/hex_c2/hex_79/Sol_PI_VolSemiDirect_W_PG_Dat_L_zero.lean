-- Prove2me | solution 1 for PI.VolSemiDirect.W.PG.Dat.L_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:03:38.699904+00:00
-- url     : https://prove2.me/submissions/97742a0e-fc30-4656-b16c-5b46c634c456

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_c5.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModComp
import Theorems.hex_79.hex_87.Thm_PI_VolSemiDirect_W_PG_Dat_L_apply
import Theorems.hex_ca.hex_7e.Thm_PI_VolSemiDirect_W_PG_Dat_h_zero_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.VolSemiDirect.W.PG.Dat
variable {D : Dat A n r}
namespace PI.VolSemiDirect.W.PG.Dat
theorem _root_.solution : D.L 0 0 = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  rw [L_apply]
  simp [h_zero_left]
end PI.VolSemiDirect.W.PG.Dat
