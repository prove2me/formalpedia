-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.arith_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:27:02.530265+00:00
-- url     : https://prove2.me/submissions/910df98d-55f7-4f88-b347-0b1fb8a415d1

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {b CK : ℝ} (r f e : ℕ) (he : 1 ≤ e) (hb : 2 ≤ b) :
    (64 : ℝ) ^ (f * (r + 1)) * (b ^ (CK * ((2 * r + 2 : ℕ) : ℝ) ^ e)) ^ f ≤
      Real.exp ((CK + 6) * ((2 * r + 2 : ℕ) : ℝ) ^ e * (f : ℝ) * Real.log b) := by
  have hb0 : (0:ℝ) < b := by linarith
  have hlb : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h1 : (1:ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * r + 2 by omega)
  have hM : (r:ℝ) + 1 ≤ ((2 * r + 2 : ℕ) : ℝ) ^ e := by
    calc (r:ℝ) + 1 ≤ ((2 * r + 2 : ℕ) : ℝ) := by
          push_cast
          linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      _ = ((2 * r + 2 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((2 * r + 2 : ℕ) : ℝ) ^ e := pow_le_pow_right₀ h1 he
  have hf : (0:ℝ) ≤ f := Nat.cast_nonneg f
  set M := ((2 * r + 2 : ℕ) : ℝ) ^ e with hMdef
  rw [← Real.rpow_natCast (64:ℝ) (f * (r + 1)), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 64),
    ← Real.rpow_natCast (b ^ (CK * M)) f, ← Real.rpow_mul hb0.le, Real.rpow_def_of_pos hb0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, h64]
  have key : 6 * Real.log 2 * ((f:ℝ) * ((r:ℝ) + 1)) ≤ 6 * Real.log b * ((f:ℝ) * M) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hM hf) (by positivity) (by linarith)
  linarith [key]
end Formalism.MainNotions.BesselShellMomentBounds
