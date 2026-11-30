-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.factorial_dvd_logCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:06:11.781593+00:00
-- url     : https://prove2.me/submissions/5153511d-97c6-4a97-84cd-a63ca98928d6

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_1c.hex_41.Def_GroundTheory_PAdicHodge_LogPowSeries
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Theorems.hex_a1.hex_cb.Thm_GroundTheory_PAdicHodge_ACris_factorial_div_succ_eq
import Theorems.hex_a3.hex_a1.Thm_GroundTheory_PAdicHodge_ACris_logCoeff_of_lt
import Theorems.hex_e6.hex_06.Thm_GroundTheory_PAdicHodge_IsAdicSum_mul_left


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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
omit hp
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (n j : ℕ) : (n.factorial : ℤ) ∣ logCoeff p n j := by
  by_cases h : n ≤ j
  · rw [logCoeff, factorial_div_succ_eq h, Nat.cast_mul]
    exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
  · rw [logCoeff_of_lt (by omega)]
    exact dvd_zero _
end GroundTheory.PAdicHodge.ACris
