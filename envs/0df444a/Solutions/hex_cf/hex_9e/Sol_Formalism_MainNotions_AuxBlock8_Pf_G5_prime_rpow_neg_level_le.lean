-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.prime_rpow_neg_level_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:56.152057+00:00
-- url     : https://prove2.me/submissions/01e35293-2755-4bc3-92ef-73ea67c8003d

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_k_ge
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (D : D7) (s : Scale) (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (-(L1 D s p : ℝ)) ≤ (((D.R.k : ℝ) * s.x ^ Scale.A) ^ 4)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hk := k_ge D
  have hx := sc_x_pos s
  have hY : 0 < ((D.R.k : ℝ) * s.x ^ Scale.A) ^ 4 := by positivity
  rw [Real.rpow_neg hp0.le]
  apply inv_anti₀ hY
  calc ((D.R.k : ℝ) * s.x ^ Scale.A) ^ 4 = (p : ℝ) ^ Real.logb p (((D.R.k : ℝ) * s.x ^ Scale.A) ^ 4) :=
        (Real.rpow_logb hp0 hp1.ne' hY).symm
    _ ≤ (p : ℝ) ^ (L1 D s p : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hp1.le
        unfold L1
        exact Nat.le_ceil _
end Formalism.MainNotions.AuxBlock8.Pf.G5
