-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.map_logFlat_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:12.764586+00:00
-- url     : https://prove2.me/submissions/4761263d-c7b5-4d28-b60c-8767ba1dd748

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_fa.hex_6d.Thm_Reformulated_AutPerF_Bcris_t_eq_logTeich
import Theorems.hex_75.hex_ee.Thm_Reformulated_AutPerF_PFlat_map_eq_twist
import Theorems.hex_88.hex_02.Thm_Reformulated_AutPerF_Bst_logFlat_twist
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat



set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
variable [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
variable (p R)
variable {p R}
namespace Reformulated.AutPerF
namespace Bst
theorem _root_.solution (e : R ≃+* R) (he : Function.Injective (e : R →+* R))
    (ϖ : PFlat p R) :
    Bst.map p (e : R →+* R) he (Bst.logFlat ϖ) =
      Bst.logFlat ϖ + algebraMap (Bcris p R) _ ((ϖ.cocycle e : ℚ_[p]) • Bcris.t p R) := by
  rw [Bst.map_logFlat, PFlat.map_eq_twist, Bst.logFlat_twist, Bcris.logTeich_padicPow, add_comm,
    Algebra.smul_def, Bcris.t_eq_logTeich]
end Bst
end Reformulated.AutPerF
