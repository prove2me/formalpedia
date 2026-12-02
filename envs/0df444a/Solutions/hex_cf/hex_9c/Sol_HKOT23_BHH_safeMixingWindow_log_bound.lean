-- Prove2me | solution 1 for HKOT23.BHH.safeMixingWindow_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:26:27.977608+00:00
-- url     : https://prove2.me/submissions/e89ef99f-1a28-452a-9c0d-388608e9e053

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {r : ℕ} (hr : 0 < r) :
    (HKOT23.BHH.safeMixingWindow r:ℝ) < 6*(Real.logb 2 (2*r)+1) := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 ((2*r:ℕ):ℝ) from
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ 2*r by omega)))
  have he : ⌈Real.logb 2 ((2*r:ℕ):ℝ)⌉₊=Nat.clog 2 (2*r) := Real.natCeil_logb_natCast 2 (2*r)
  rw [he] at hceil
  unfold HKOT23.BHH.safeMixingWindow
  push_cast at hceil ⊢
  linarith
