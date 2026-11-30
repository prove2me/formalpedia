-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.div_natCast_prime_mem_valBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:34.12966+00:00
-- url     : https://prove2.me/submissions/23631040-e9cb-4d5f-ac13-79f554577339

import Mathlib
import Definitions.hex_0b.hex_99.Def_GroundTheory_LocalFields_PadicExp
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Theorems.hex_14.hex_e6.Thm_GroundTheory_LocalField_div_natCast_mem_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p] [CharZero K]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution {a : ℤ} {x : K}
    (hx : x ∈ valBall K (a + absRamificationIndex K)) : x / p ∈ valBall K a := by
  have h := div_natCast_mem_valBall p hx hp.out.ne_zero
  rw [padicValNat_self, Nat.cast_one, mul_one, add_sub_cancel_right] at h
  exact h
end GroundTheory.PAdicHodge.SenTateChar
