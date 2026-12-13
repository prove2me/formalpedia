-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.GaugeFrame.low_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:28.185553+00:00
-- url     : https://prove2.me/submissions/072f39bd-d664-4010-bf76-11fb960c7f71

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_65.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFrameIso_MulFirstColumnOfUnitColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GaugeFrame
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (τ : S →+* S)
variable {m : ℕ}
theorem solution (K : Matrix (Fin (m + 1)) (Fin (m + 1)) S) (i j : Fin m) :
    low K i j = K i.succ j.succ := by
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
  | (try unfold low; try unfold i.succ; try unfold j.succ; first | rfl | simp_all | ring | omega | grind | aesop)
