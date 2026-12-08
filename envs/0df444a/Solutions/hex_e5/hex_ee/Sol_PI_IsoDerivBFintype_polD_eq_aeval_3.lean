-- Prove2me | solution 3 for PI.IsoDerivBFintype.polD_eq_aeval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:12:08.833416+00:00
-- url     : https://prove2.me/submissions/fc81fa3c-c348-47e2-9f13-1f71a85a88ab

import Mathlib
import Definitions.hex_79.hex_ac.Def_Formalism_PeriodIntegrals_IsoDerivB
import Definitions.hex_51.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ExistsOePerm
import Definitions.hex_fd.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_ApplyAt0EqSum
import Definitions.hex_d1.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDerivative_IsoDerivB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.IsoDerivBFintype
open PI.IsoDerivB
variable {T : Type} {N N' : ℕ} (s : T → ℂ) (y' : T → Matrix (Fin N') (Fin N') ℂ)
theorem solution (Q : MvPolynomial (FrV T N) ℂ) :
    polD s Q y' = MvPolynomial.aeval (gD s y') Q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold polD; try unfold MvPolynomial.aeval; first | rfl | ring | abel | norm_num | simp_all | grind)
