-- Prove2me | solution 1 for Cycbp.main_logb
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:07:46.076936+00:00
-- url     : https://prove2.me/submissions/72e95d6c-d8e3-4e53-98e8-ef0adad9fa72

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_54.hex_e5.Thm_Cycbp_main
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem F_cast {k : ℕ} (hk : 4 ≤ k) : (F k : ℤ) = (k : ℤ) ^ 2 - 4 * k + 2 := by
  unfold F
  have : 4 * k ≤ k ^ 2 := by nlinarith
  push_cast [this]
  ring

end Cycbp

namespace Cycbp

/-- `r n k` equals the ceiling of the real logarithm `log_{k−1}(n + F)` (for every `n`, `k`). -/
theorem r_eq_ceil_logb (n k : ℕ) :
    r n k = ⌈Real.logb ((k - 1 : ℕ) : ℝ) ((n + F k : ℕ) : ℝ)⌉₊ :=
  (Real.natCeil_logb_natCast _ _).symm

end Cycbp

open Cycbp

/-- **The headline theorem**, real-logarithm form: for every odd `k ≥ 5` and every `n ≥ k`,
`M_{C_k}(n) = max((k+1)/2, ⌈log_{k−1}(n + k² − 4k + 2)⌉)`. -/
theorem solution (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n =
      max ((k + 1) / 2) ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2)⌉₊ := by
  rw [main k n hodd hk hkn, r_eq_ceil_logb]
  have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have h2 : ((F k : ℕ) : ℝ) = (k : ℝ) ^ 2 - 4 * k + 2 := by
    have := F_cast (show 4 ≤ k by omega)
    exact_mod_cast this
  rw [h1, Nat.cast_add, h2,
    show (n : ℝ) + ((k : ℝ) ^ 2 - 4 * k + 2) = (n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2 by ring]
