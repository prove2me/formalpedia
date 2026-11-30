-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.yc_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:59.627798+00:00
-- url     : https://prove2.me/submissions/645d3443-c412-4a8f-89cb-3cac3ba84616

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] (b B η h : ℕ) (hb : b ≤ h)
    (hbB : b ≤ B + 2 * η) (hBb : B ≤ b) :
    b - B + 1 + 2 * padicValNat l (b.choose (B - 1)) ≤ 2 * ⌈(η : ℝ) + 1 / 2 + Real.logb l h⌉₊ := by
  obtain ⟨v, hv⟩ : ∃ v, v = padicValNat l (b.choose (B - 1)) := ⟨_, rfl⟩
  rw [← hv]
  have hvlog : v ≤ Nat.log l b := by
    rw [hv, ← Nat.factorization_def _ hl.out]
    exact Nat.factorization_choose_le_log
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have hvle : (v : ℝ) ≤ Real.logb l h := by
    rcases Nat.eq_zero_or_pos v with hv0 | hv0
    · rw [hv0, Nat.cast_zero]
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · rw [h0, Nat.cast_zero, Real.logb_zero]
      · exact Real.logb_nonneg hl1 (by exact_mod_cast h0)
    · have hb0 : b ≠ 0 := by
        rintro rfl
        rw [Nat.log_zero_right] at hvlog
        omega
      have hpow : l ^ v ≤ h :=
        (Nat.pow_le_pow_right hl.out.pos hvlog).trans ((Nat.pow_log_le_self l hb0).trans hb)
      have hh : (0 : ℝ) < h := by exact_mod_cast (Nat.pos_of_ne_zero hb0).trans_le hb
      rw [Real.le_logb_iff_rpow_le hl1 hh, Real.rpow_natCast]
      exact_mod_cast hpow
  have hcl := Nat.le_ceil ((η : ℝ) + 1 / 2 + Real.logb l h)
  have h1 : ((b - B : ℕ) : ℝ) ≤ 2 * η := by exact_mod_cast (by omega : b - B ≤ 2 * η)
  have key : ((b - B + 1 + 2 * v : ℕ) : ℝ) ≤ ((2 * ⌈(η : ℝ) + 1 / 2 + Real.logb l h⌉₊ : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast key
end Formalism.MainNotions.N.Ln34.LevelExpansions
