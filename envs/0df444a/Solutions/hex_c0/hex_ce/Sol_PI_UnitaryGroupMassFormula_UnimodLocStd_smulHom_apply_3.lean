-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:09.434221+00:00
-- url     : https://prove2.me/submissions/0499e652-a5ab-4ff3-9a69-6d7ad090329d

import Mathlib
import Definitions.hex_a4.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_Development
import Definitions.hex_b0.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RelIdxNeZeroOfLeLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution (w : ℂ) (v : V) : smulHom w v = w • v := by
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
  | (try unfold smulHom; first | rfl | simp_all | ring | omega | grind | aesop)
