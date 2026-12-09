-- Prove2me | solution 1 for Chemla2026.floor_gain_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:15:12.857542+00:00
-- url     : https://prove2.me/submissions/6a27e6d4-a6fa-465a-8b9b-8337b634ebd1

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib
open Chemla2026

theorem solution {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (hη : 0 ≤ η) (b : Profile c)
    (i : Fin N) (r : ℕ) (hrc : r ≤ c i) (hrt : r ≤ topIdx b) :
    0 ≤ payoff η (Function.update b i (floorMap (c i) r (b i))) i - payoff η b i := by
  have hnn : ∀ b' : Profile c, 0 ≤ payoff η b' i := by
    intro b'
    unfold payoff winProb
    have hlt := (b' i).isLt
    have hle : ((b' i : ℕ) : ℝ) ≤ ((c i : ℕ) : ℝ) := by exact_mod_cast (by omega : (b' i : ℕ) ≤ c i)
    apply mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) hη)
    split_ifs <;> positivity
  by_cases hr : r ≤ (b i : ℕ)
  · have : floorMap (c i) r (b i) = b i := by
      ext
      simp only [floorMap]
      omega
    rw [this, Function.update_eq_self, sub_self]
  · push_neg at hr
    have h0 : payoff η b i = 0 := by
      unfold payoff winProb
      rw [if_neg (by omega), mul_zero]
    rw [h0, sub_zero]
    exact hnn _


