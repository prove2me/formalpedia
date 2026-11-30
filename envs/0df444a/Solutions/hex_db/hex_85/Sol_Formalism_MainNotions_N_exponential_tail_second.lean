-- Prove2me | solution 1 for Formalism.MainNotions.N.exponential_tail_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:44:53.049649+00:00
-- url     : https://prove2.me/submissions/ecc12e10-feef-4204-92be-59fe8af1bd99

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_39.hex_3b.Thm_Formalism_MainNotions_N_exp_le_natCast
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
theorem _root_.solution (x y f m : ℝ) (q d : ℕ) (hx0 : 0 < x) (hy : 0 < y) (hm0 : 0 ≤ m)
    (hf : f ≤ 2 * x ^ 3) (hm : m ≤ 2 * x ^ 3) (hq : y ≤ Real.log q) (hd : y ≤ Real.log d) :
    f * m / ((min q d : ℕ) : ℝ) ≤ 4 * x ^ 6 * Real.exp (-(1 * y)) := by
  have eq' : Real.exp y ≤ (q : ℝ) := exp_le_natCast q y hy hq
  have ed' : Real.exp y ≤ (d : ℝ) := exp_le_natCast d y hy hd
  have hmin : Real.exp y ≤ ((min q d : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min eq' ed'
  have hey : 0 < Real.exp y := Real.exp_pos y
  have hmin0 : 0 < ((min q d : ℕ) : ℝ) := lt_of_lt_of_le hey hmin
  have hx3 : 0 ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0.le 3)
  have hfm : f * m ≤ 4 * x ^ 6 := by
    calc f * m ≤ 2 * x ^ 3 * m := mul_le_mul_of_nonneg_right hf hm0
      _ ≤ 2 * x ^ 3 * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hm hx3
      _ = 4 * x ^ 6 := by ring
  have h6 : 0 ≤ 4 * x ^ 6 := mul_nonneg (by norm_num) (pow_nonneg hx0.le 6)
  calc f * m / ((min q d : ℕ) : ℝ) ≤ 4 * x ^ 6 / ((min q d : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hfm hmin0.le
    _ ≤ 4 * x ^ 6 / Real.exp y := div_le_div_of_nonneg_left h6 hey hmin
    _ = 4 * x ^ 6 * Real.exp (-(1 * y)) := by
        rw [one_mul, Real.exp_neg, div_eq_mul_inv]
end Formalism.MainNotions.N
