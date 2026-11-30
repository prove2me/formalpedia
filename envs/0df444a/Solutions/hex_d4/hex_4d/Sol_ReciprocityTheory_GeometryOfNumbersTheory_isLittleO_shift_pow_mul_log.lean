-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.isLittleO_shift_pow_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:10:42.34406+00:00
-- url     : https://prove2.me/submissions/04aee42c-b333-42cb-ab23-bae6193f5a49

import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Theorems.hex_f6.hex_8f.Thm_ReciprocityTheory_GeometryOfNumbersTheory_isLittleO_pow_mul_log
import Theorems.hex_1c.hex_36.Thm_ReciprocityTheory_GeometryOfNumbersTheory_isEquivalent_add_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (D j : ℕ) :
    (fun n : ℕ => ((n + j : ℕ) : ℝ) ^ D * Real.log (((n + j : ℕ) : ℝ) + 1)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1) := by
  have h1 := (isLittleO_pow_mul_log D).comp_tendsto (tendsto_add_atTop_nat j)
  have h2 := (isEquivalent_add_pow (D + 1) j).isBigO
  have h3 := h1.trans_isBigO (h2.congr_left (fun n => by simp))
  exact h3
end ReciprocityTheory.GeometryOfNumbersTheory
