-- Prove2me | solution 1 for GlobalTheory.GramHeight.const_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:19:11.804128+00:00
-- url     : https://prove2.me/submissions/8464965b-2358-4f95-a706-899089f4ed3d

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsZEquivGramBoundedMinorsStatement
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramHeight
variable (D : D7)
namespace GlobalTheory.GramHeight
theorem _root_.solution {b ρ : ℝ} (hb : 2 ≤ b) (r n : ℕ) (h0 : 0 ≤ ρ) (hρ : ρ ≤ b ^ (n + 2)) :
    4 ^ (r + 1) * (((r + 1).factorial : ℕ) : ℝ) ^ 2 * ρ ^ (2 * (r + 1)) ≤ (b ^ ((2 * r + 2) ^ 2)) ^ (n + 4) := by
  have hb1 : (1:ℝ) ≤ b := by linarith
  have h1 : ρ ^ (2 * (r + 1)) ≤ b ^ ((n + 2) * (2 * (r + 1))) := by
    rw [pow_mul b (n + 2)]; exact pow_le_pow_left₀ h0 hρ _
  have h2 : (4:ℝ) ^ (r + 1) ≤ b ^ (2 * (r + 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  have h3 : ((((r + 1).factorial : ℕ) : ℝ)) ^ 2 ≤ b ^ (2 * (r + 1) ^ 2) := by
    have hf : (((r + 1).factorial : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by
      exact_mod_cast Nat.factorial_le_pow (r + 1)
    have hs2 : ((r + 1 : ℕ) : ℝ) ≤ b ^ (r + 1) := by
      have : ((r + 1 : ℕ) : ℝ) ≤ (2:ℝ) ^ (r + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := r + 1)).le
      exact this.trans (pow_le_pow_left₀ (by norm_num) hb _)
    calc (((r + 1).factorial : ℕ) : ℝ) ^ 2 ≤ (((r + 1 : ℕ) : ℝ) ^ (r + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hf 2
      _ ≤ ((b ^ (r + 1)) ^ (r + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs2 _) 2
      _ = b ^ (2 * (r + 1) ^ 2) := by rw [← pow_mul, ← pow_mul]; ring_nf
  calc 4 ^ (r + 1) * (((r + 1).factorial : ℕ) : ℝ) ^ 2 * ρ ^ (2 * (r + 1))
      ≤ b ^ (2 * (r + 1)) * b ^ (2 * (r + 1) ^ 2) * b ^ ((n + 2) * (2 * (r + 1))) :=
        mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) h1 (by positivity) (by positivity)
    _ = b ^ (2 * (r + 1) + 2 * (r + 1) ^ 2 + (n + 2) * (2 * (r + 1))) := by rw [pow_add, pow_add]
    _ ≤ b ^ ((2 * r + 2) ^ 2 * (n + 4)) := pow_le_pow_right₀ hb1 (by nlinarith [Nat.zero_le (r * n)])
    _ = (b ^ ((2 * r + 2) ^ 2)) ^ (n + 4) := by rw [pow_mul]
end GlobalTheory.GramHeight
