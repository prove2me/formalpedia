-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_pow_8ae4b9108906
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:22:45.095105+00:00
-- url     : https://prove2.me/submissions/60197780-39c2-428f-9557-07bca79a525b

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_e4.hex_23.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25
import Theorems.hex_80.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_mul_f9adee63fc4e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (h : HermNorm n) {k : ℕ} (d : ℕ) {g : MvPolynomial (Fin k × Fin n) ℚ} (hg : g ≠ 0)
    (m : ℕ) : chowHtAt h k (m * d) (g ^ m) = m * chowHtAt h k d g := by
  induction m with
  | zero =>
    rw [zero_mul, pow_zero, Nat.cast_zero, zero_mul, ← C_1]
    exact chowHtAt_C h k one_ne_zero
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul, chowHtAt_mul h k _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
