-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.num_Gs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:09.848135+00:00
-- url     : https://prove2.me/submissions/b89570e0-667a-449a-8944-09c8ef5394d1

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
theorem _root_.solution (D : D7) (Ch b ka : ℝ) (hCh : 0 ≤ Ch) (hb : 2 ≤ b) (hka : 0 < ka)
    (hk1 : ka ≤ b ^ Ch) (hk2 : ka⁻¹ ≤ b ^ Ch) :
    (GsC D ka)⁻¹ ≤ b ^ (2 * Ch * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) := by
  have hGs : GsC D ka = ka ^ (2 * D.R.rS * (D.R.rS + 1)) := by
    unfold GsC
    rw [inv_pow, ← pow_mul]
    field_simp
    ring
  have hb1 : (1 : ℝ) ≤ b := by linarith
  rw [hGs, ← inv_pow]
  calc (ka⁻¹) ^ (2 * D.R.rS * (D.R.rS + 1)) ≤ (b ^ Ch) ^ (2 * D.R.rS * (D.R.rS + 1)) :=
        pow_le_pow_left₀ (inv_nonneg.mpr hka.le) hk2 _
    _ = b ^ (Ch * ((2 * D.R.rS * (D.R.rS + 1) : ℕ) : ℝ)) := by
        rw [Real.rpow_mul_natCast (by linarith)]
    _ ≤ b ^ (2 * Ch * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hb1
        have e : ((2 * D.R.rS * (D.R.rS + 1) : ℕ) : ℝ) ≤ 2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 := by
          push_cast
          nlinarith [(Nat.cast_nonneg D.R.rS : (0 : ℝ) ≤ D.R.rS)]
        have e2 := mul_le_mul_of_nonneg_left e hCh
        linarith
end Formalism.MainNotions.TheoremBConstants
