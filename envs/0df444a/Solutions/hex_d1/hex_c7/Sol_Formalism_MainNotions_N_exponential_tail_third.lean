-- Prove2me | solution 1 for Formalism.MainNotions.N.exponential_tail_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:32:50.337379+00:00
-- url     : https://prove2.me/submissions/8270004a-8ade-419e-8be6-68637bff1967

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution (x o r : ℝ) (f : ℕ) (hx0 : 0 < x) (ho : |o| ≤ 1 / 16) (hxf : x ≤ (f : ℝ))
    (hr_hi : r ≤ 2 * x ^ 5) :
    r * (7 / 8 + o) ^ f ≤ 2 * x ^ 5 * Real.exp (-(Real.log (16 / 15) * x ^ (1 : ℝ))) := by
  have hb0 : 0 ≤ 7 / 8 + o := by
    have := (abs_le.mp ho).1
    linarith
  have hb1 : 7 / 8 + o ≤ 15 / 16 := by
    have := (abs_le.mp ho).2
    linarith
  have hl : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
  have hpow : (7 / 8 + o) ^ f ≤ Real.exp (-(Real.log (16 / 15) * x ^ (1 : ℝ))) := by
    calc (7 / 8 + o) ^ f ≤ (15 / 16 : ℝ) ^ f := pow_le_pow_left₀ hb0 hb1 f
      _ = Real.exp (-(Real.log (16 / 15) * (f : ℝ))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        congr 1
        rw [show (15 / 16 : ℝ) = (16 / 15)⁻¹ by norm_num, Real.log_inv]
        ring
      _ ≤ Real.exp (-(Real.log (16 / 15) * x ^ (1 : ℝ))) := by
        rw [Real.rpow_one]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hxf hl.le
        linarith
  have h5 : 0 ≤ 2 * x ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hx0.le 5)
  calc r * (7 / 8 + o) ^ f ≤ 2 * x ^ 5 * (7 / 8 + o) ^ f :=
        mul_le_mul_of_nonneg_right hr_hi (pow_nonneg hb0 f)
    _ ≤ 2 * x ^ 5 * Real.exp (-(Real.log (16 / 15) * x ^ (1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow h5
end Formalism.MainNotions.N
