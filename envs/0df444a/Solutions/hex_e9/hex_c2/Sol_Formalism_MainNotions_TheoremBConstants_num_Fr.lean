-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.num_Fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:46:50.710198+00:00
-- url     : https://prove2.me/submissions/4f2cab71-b9a4-4794-a0c5-22cba2c8891d

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (D : D7) (Ch Cf b ka : ℝ) (hCh : 0 ≤ Ch) (hCf : 0 ≤ Cf) (hb : 2 ≤ b) (hka : 0 < ka)
    (hk1 : ka ≤ b ^ Ch) (hk2 : ka⁻¹ ≤ b ^ Ch) :
    FrC D Cf ka ≤ b ^ (2 * Ch * Cf * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) := by
  unfold FrC
  have hb0 : 0 < b := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  set m : ℝ := ((2 * D.R.rS + 2 : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hrm : (D.R.rS : ℝ) ≤ m := by
    rw [hm]; push_cast; linarith [(Nat.cast_nonneg D.R.rS : (0 : ℝ) ≤ D.R.rS)]
  have M1 : max ka⁻¹ (ka⁻¹)⁻¹ ≤ b ^ Ch := by
    rw [inv_inv]; exact max_le hk2 hk1
  have M2 : max (ka ^ D.R.rS) (ka ^ D.R.rS)⁻¹ ≤ b ^ (Ch * (D.R.rS : ℝ)) := by
    rw [Real.rpow_mul_natCast hb0.le]
    apply max_le
    · exact pow_le_pow_left₀ hka.le hk1 _
    · rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hka.le) hk2 _
  have P1 : max ka⁻¹ (ka⁻¹)⁻¹ ^ (Cf * m ^ 2) ≤ b ^ (Ch * (Cf * m ^ 2)) := by
    rw [Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow (le_max_of_le_left (inv_nonneg.mpr hka.le)) M1 (by positivity)
  have P2 : max (ka ^ D.R.rS) (ka ^ D.R.rS)⁻¹ ^ (Cf * m) ≤ b ^ (Ch * (D.R.rS : ℝ) * (Cf * m)) := by
    rw [Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow (le_max_of_le_left (pow_nonneg hka.le _)) M2 (by positivity)
  calc _ ≤ b ^ (Ch * (Cf * m ^ 2)) * b ^ (Ch * (D.R.rS : ℝ) * (Cf * m)) :=
        mul_le_mul P1 P2 (by positivity) (by positivity)
    _ = b ^ (Ch * (Cf * m ^ 2) + Ch * (D.R.rS : ℝ) * (Cf * m)) := (Real.rpow_add hb0 _ _).symm
    _ ≤ b ^ (2 * Ch * Cf * m ^ 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hb1
        have : Ch * Cf * ((D.R.rS : ℝ) * m) ≤ Ch * Cf * (m * m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrm hm0) (mul_nonneg hCh hCf)
        nlinarith
end Formalism.MainNotions.TheoremBConstants
