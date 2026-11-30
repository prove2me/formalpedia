-- Prove2me | solution 1 for Reformulated.AutPerF.PFlat.cocycle_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:36.394419+00:00
-- url     : https://prove2.me/submissions/42aa8df9-948a-41e0-8df8-7252074c054a

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_75.hex_ee.Thm_Reformulated_AutPerF_PFlat_map_eq_twist
import Theorems.hex_03.hex_96.Thm_Reformulated_AutPerF_PFlat_twist_injective
import Theorems.hex_63.hex_4e.Thm_Reformulated_AutPerF_isPrimitive_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
namespace PFlat
theorem _root_.solution (ϖ : PFlat p R) (e : R ≃+* R) (c : ℤ_[p]) :
    ϖ.cocycle e = c ↔ PFlat.map p (e : R →+* R) ϖ = ϖ.twist (padicPow (eps p R) c) := by
  rw [PFlat.map_eq_twist]
  exact ((PFlat.twist_injective ϖ).comp (isPrimitive_eps p R).padicPow_injective).eq_iff.symm
end PFlat
end Reformulated.AutPerF
