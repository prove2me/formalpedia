-- Prove2me | solution 1 for SymBoolFunc.log_choose_middle_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:47.111209+00:00
-- url     : https://prove2.me/submissions/6c8e1f5d-d509-4d2e-ab22-896a5b5de165

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates

section

namespace SymBoolFunc

open Complex
open scoped Real

/-- `log C(n, n̄) - log C(n, t) ≤ u²/(4(t+1))` for `2t + u = n`. -/
theorem log_choose_middle_sub_le__sol {n t u : ℕ} (heq : 2 * t + u = n) :
    Real.log (n.choose (n / 2)) - Real.log (n.choose t) ≤ (u : ℝ) ^ 2 / (4 * (t + 1)) := by
  set s := n / 2 - t with hs
  set b := n - 2 * (n / 2) with hb
  have hsu : u = 2 * s + b := by omega
  -- telescoping
  have htel : ∀ m : ℕ, m ≤ s →
      Real.log (n.choose (t + m)) - Real.log (n.choose t) ≤
        ((m : ℝ) * (u : ℝ) - (m : ℝ) ^ 2) / (t + 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hk : t + m + 1 ≤ n := by omega
      have hpos : (0 : ℝ) < n.choose (t + m) := by exact_mod_cast Nat.choose_pos (by omega)
      have hstep : (n.choose (t + m + 1) : ℝ) * (t + m + 1) = n.choose (t + m) * (n - (t + m)) := by
        have := Nat.choose_succ_right_eq n (t + m)
        have h' : ((n.choose (t + m + 1) * (t + m + 1) : ℕ) : ℝ) =
            ((n.choose (t + m) * (n - (t + m)) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast [Nat.cast_sub (show t + m ≤ n by omega)] at h'
        linarith
      have hratio : Real.log (n.choose (t + m + 1)) - Real.log (n.choose (t + m)) ≤
          ((n : ℝ) - 2 * (t + m) - 1) / (t + 1) := by
        have hq : (n.choose (t + m + 1) : ℝ) =
            n.choose (t + m) * ((n - (t + m)) / (t + m + 1)) := by
          field_simp; linarith
        have hnum : (0 : ℝ) < n - (t + m) := by
          have : ((t + m : ℕ) : ℝ) < n := by exact_mod_cast (show t + m < n by omega)
          push_cast at this; linarith
        rw [hq, Real.log_mul hpos.ne' (by positivity), add_sub_cancel_left]
        calc Real.log ((n - (t + m)) / (t + m + 1)) ≤ (n - (t + m)) / (t + m + 1) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
          _ = ((n : ℝ) - 2 * (t + m) - 1) / (t + m + 1) := by field_simp; ring
          _ ≤ ((n : ℝ) - 2 * (t + m) - 1) / (t + 1) := by
              apply div_le_div_of_nonneg_left _ (by positivity) (by linarith)
              have : ((2 * (t + m) + 1 : ℕ) : ℝ) ≤ n := by
                exact_mod_cast (show 2 * (t + m) + 1 ≤ n by omega)
              push_cast at this; linarith
      have := ih (by omega)
      rw [show t + (m + 1) = t + m + 1 by ring]
      have hu : (u : ℝ) = n - 2 * t := by
        have : ((2 * t + u : ℕ) : ℝ) = n := by exact_mod_cast heq
        push_cast at this; linarith
      calc _ = (Real.log (n.choose (t + m + 1)) - Real.log (n.choose (t + m))) +
            (Real.log (n.choose (t + m)) - Real.log (n.choose t)) := by ring
        _ ≤ ((n : ℝ) - 2 * (t + m) - 1) / (t + 1) + ((m : ℝ) * u - (m : ℝ) ^ 2) / (t + 1) :=
            add_le_add hratio this
        _ = (((m + 1 : ℕ) : ℝ) * u - ((m + 1 : ℕ) : ℝ) ^ 2) / (t + 1) := by
            rw [hu]; push_cast; ring
  have h := htel s le_rfl
  rw [show t + s = n / 2 by omega] at h
  have h2 : (s : ℝ) * u - (s : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((u : ℝ) - 2 * s)]
  calc _ ≤ ((s : ℝ) * u - (s : ℝ) ^ 2) / (t + 1) := h
    _ ≤ ((u : ℝ) ^ 2 / 4) / (t + 1) := div_le_div_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [div_div]

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.log_choose_middle_sub_le__sol := @SymBoolFunc.log_choose_middle_sub_le__sol
