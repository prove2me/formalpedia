-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.log_size_bound_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:52:35.600144+00:00
-- url     : https://prove2.me/submissions/134de35b-2f68-4382-8e4c-ed7676aa240e

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (p n' m : ℕ) (TT : Finset (Fin n')) (X : Fin n' → Fin (m + 1) → ℤ) (a : ℝ) (hp : 1 < p) (ha : 1 ≤ a)
    (h0 : ∀ s, s ∉ TT → ellWt (lamAt X s) = 0)
    (h1 : ∀ s ∈ TT, ((ellWt (lamAt X s) : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤ a ^ 2) :
    ((kap1 p X : ℕ) : ℝ) ≤ 2 * (TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.logb p a := Real.logb_nonneg hp' ha
  unfold kap1
  rw [Nat.cast_sum]
  have hterm : ∀ s, (((if ellWt (lamAt X s) = 0 then 0 else N0 (m + 1) * deF p (m + 1) (ellWt (lamAt X s)) : ℕ)) : ℝ) ≤
      if s ∈ TT then 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a else 0 := by
    intro s
    by_cases hs : s ∈ TT
    · rw [if_pos hs]
      split_ifs with hz
      · rw [Nat.cast_zero]
        exact mul_nonneg (by positivity) hlog
      · rw [Nat.cast_mul]
        have hN0 : ((N0 (m + 1) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have : N0 (m + 1) ≤ (m + 1) ^ 2 := by
            unfold N0
            calc (m + 1) * (m + 1 - 1) / 2 ≤ (m + 1) * (m + 1 - 1) := Nat.div_le_self _ _
              _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              _ = (m + 1) ^ 2 := by ring
          exact_mod_cast this
        have hde : ((deF p (m + 1) (ellWt (lamAt X s)) : ℕ) : ℝ) ≤ 2 * Real.logb p a := by
          unfold deF
          have hpos : (0 : ℝ) < ((ellWt (lamAt X s) + (m + 1) - 1 : ℕ) : ℝ) := by
            have : 0 < ellWt (lamAt X s) + (m + 1) - 1 := by omega
            exact_mod_cast this
          have hle : ((ellWt (lamAt X s) + (m + 1) - 1 : ℕ) : ℝ) ≤ a ^ 2 := by
            have h2 : ((ellWt (lamAt X s) + (m + 1) - 1 : ℕ) : ℝ) ≤ ((ellWt (lamAt X s) + (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le _ _
            have h3 := h1 s hs
            rw [Nat.cast_add] at h2
            linarith
          calc ((Nat.log p (ellWt (lamAt X s) + (m + 1) - 1) : ℕ) : ℝ)
              ≤ Real.logb p ((ellWt (lamAt X s) + (m + 1) - 1 : ℕ) : ℝ) := Real.natLog_le_logb _ _
            _ ≤ Real.logb p (a ^ 2) := Real.logb_le_logb_of_le hp' hpos hle
            _ = 2 * Real.logb p a := by rw [Real.logb_pow]; norm_num
        calc ((N0 (m + 1) : ℕ) : ℝ) * ((deF p (m + 1) (ellWt (lamAt X s)) : ℕ) : ℝ)
            ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.logb p a) := mul_le_mul hN0 hde (Nat.cast_nonneg _) (by positivity)
          _ = 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a := by ring
    · rw [if_neg hs, if_pos (h0 s hs), Nat.cast_zero]
  calc _ ≤ ∑ s : Fin n', (if s ∈ TT then 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a else 0) :=
        Finset.sum_le_sum fun s _ => hterm s
    _ = _ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
end Formalism.MainNotions.TestSideCounting
