-- Prove2me | solution 1 for PI.VolSemiDirect.W.PG.Dat.Pi_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T10:53:45.447714+00:00
-- url     : https://prove2.me/submissions/39f7af35-ffb1-4944-9277-e79174ebd6da

import Mathlib
import Definitions.hex_76.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjGen
import Definitions.hex_ea.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HermitianIsotropicProjComplement
import Theorems.hex_36.hex_4d.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_apply
import Theorems.hex_7e.hex_fc.Thm_PI_VolSemiDirect_W_PG_Dat_pW_apply
import Theorems.hex_fb.hex_bd.Thm_PI_VolSemiDirect_W_PG_Dat_pW_pW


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
theorem _root_.solution (H : D.Hyp) (v : n → A) : D.Pi LinearMap.id v = v := by
  rw [Pi_apply, LinearMap.id_apply, pW_pW H, pW_apply]
  abel
end PI.VolSemiDirect.W.PG.Dat
