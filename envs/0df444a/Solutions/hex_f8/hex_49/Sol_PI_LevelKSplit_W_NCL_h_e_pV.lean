-- Prove2me | solution 1 for PI.LevelKSplit.W.NCL.h_e_pV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T09:59:52.898691+00:00
-- url     : https://prove2.me/submissions/5f3c4271-4583-4ee8-9383-c12aa72743bd

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_d0.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevLSubPerp
import Theorems.hex_e6.hex_25.Thm_PI_LevelKSplit_W_NCL_pV_apply
import Theorems.hex_64.hex_82.Thm_P2M_PI_LevelKSplit_W_NCL_h_e_pX__b554c032a98d
import Theorems.hex_ac.hex_b2.Thm_PI_LevelKSplit_W_NCL_h_e_pXv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PI.LevelKSplit.W.NCL
open PI.VolSemiDirect.W.PG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
private theorem h_sub_lemma_5 (D : Dat A n r) (v x y : n → A) : D.h v (x - y) = D.h v x - D.h v y :=
  map_sub (D.hL v) x y
variable {D : Dat A n r}
section Hyp
variable (H : D.Hyp)
include H
end Hyp
end PI.LevelKSplit.W.NCL
end
end

set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCL
open PI.VolSemiDirect.W.PG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
variable {D : Dat A n r}
variable (H : D.Hyp)
include H
namespace PI.LevelKSplit.W.NCL
theorem _root_.solution (c : Fin r) (x : n → A) : D.h (D.e c) (pV D x) = 0 := by
  rw [pV_apply, h_sub_lemma_5, h_sub_lemma_5, h_e_pX' H, h_e_pXv H]
  ring
end PI.LevelKSplit.W.NCL
