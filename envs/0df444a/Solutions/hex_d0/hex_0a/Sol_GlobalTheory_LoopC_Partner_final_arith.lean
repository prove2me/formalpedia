-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.final_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:32:50.852918+00:00
-- url     : https://prove2.me/submissions/f5204541-3fe9-4cb0-94c1-c02dd4582b9a

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {N De H C : ℝ} {r f : ℕ} (hr : 1 ≤ r) (hN0 : 0 ≤ N) (hN : N ≤ H) (hD0 : 1 ≤ De) (hD : De ≤ H)
    (hC : 37 ≤ C) :
    N ^ (2 * r) * De ^ r * 9 ^ (1 * f) * H ^ (9 * 1 + 9 * 1 * r + 16 * r ^ 2) ≤ C ^ f * H ^ (C * (r : ℝ) ^ 2) := by
  have hH : 1 ≤ H := hD0.trans hD
  have h1 : N ^ (2 * r) ≤ H ^ (2 * r) := pow_le_pow_left₀ hN0 hN _
  have h2 : De ^ r ≤ H ^ r := pow_le_pow_left₀ (by linarith) hD _
  have h3 : (9 : ℝ) ^ (1 * f) ≤ C ^ f := by
    rw [one_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hexp : ((2 * r + r + (9 * 1 + 9 * 1 * r + 16 * r ^ 2) : ℕ) : ℝ) ≤ C * (r : ℝ) ^ 2 := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    nlinarith
  have h4 : H ^ (2 * r + r + (9 * 1 + 9 * 1 * r + 16 * r ^ 2)) ≤ H ^ (C * (r : ℝ) ^ 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH hexp
  calc N ^ (2 * r) * De ^ r * 9 ^ (1 * f) * H ^ (9 * 1 + 9 * 1 * r + 16 * r ^ 2)
      ≤ H ^ (2 * r) * H ^ r * C ^ f * H ^ (9 * 1 + 9 * 1 * r + 16 * r ^ 2) := by
        have hH0 : 0 ≤ H := by linarith
        have s1 : N ^ (2 * r) * De ^ r ≤ H ^ (2 * r) * H ^ r :=
          mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg hH0 _)
        have s2 : N ^ (2 * r) * De ^ r * 9 ^ (1 * f) ≤ H ^ (2 * r) * H ^ r * C ^ f :=
          mul_le_mul s1 h3 (by positivity) (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
        exact mul_le_mul_of_nonneg_right s2 (pow_nonneg hH0 _)
    _ = C ^ f * H ^ (2 * r + r + (9 * 1 + 9 * 1 * r + 16 * r ^ 2)) := by
        rw [pow_add, pow_add]
        ring
    _ ≤ C ^ f * H ^ (C * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h4 (pow_nonneg (by linarith) _)
end GlobalTheory.LoopC.Partner
