-- Prove2me | solution 1 for P2M_GlobalTheory_T_dual_eq_smul_of_forall_dvd__d9c374b9bcfc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:30.572857+00:00
-- url     : https://prove2.me/submissions/f3bd637a-7858-496d-88c6-707e899e2aa0

import Mathlib
import Definitions.hex_b9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEqSmulOfForallDvd
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_38.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEqSmulOfForallDvdStatement
import Theorems.hex_51.hex_17.Thm_GlobalTheory_dual_eq_smul_of_forall_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (a : O), (∀ x : O, a * x = 0 → x = 0) → ∀ l : Module.Dual O M, (∀ w, a ∣ l w) → ∃ l' : Module.Dual O M, l = a • l' := by
  first | exact @GlobalTheory.dual_eq_smul_of_forall_dvd | exact GlobalTheory.dual_eq_smul_of_forall_dvd | (intros; apply GlobalTheory.dual_eq_smul_of_forall_dvd <;> assumption)
end _root_.GlobalTheory.T
