-- Prove2me | solution 1 for HKOT23.BHH.doubled_window_mixing_margin
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:27.385451+00:00
-- url     : https://prove2.me/submissions/36f09bf8-40bc-49f5-aa55-f27a0d32769f

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (ell : ℕ) (hell : 0 < ell) :
    (1/(2*Real.sqrt (ell:ℝ)))*Real.sqrt (2*ell:ℕ) ≤ 3/4 := by
  have hL : 0 < (ell:ℝ) := Nat.cast_pos.mpr hell
  have hs : 0 < Real.sqrt (ell:ℝ) := Real.sqrt_pos.mpr hL
  have ht : Real.sqrt (2*ell:ℕ) ≤ (3/2)*Real.sqrt (ell:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · simp only [Nat.cast_mul,Nat.cast_ofNat]
      nlinarith [Real.sq_sqrt hL.le]
  calc
    _ = Real.sqrt (2*ell:ℕ)/(2*Real.sqrt (ell:ℝ)) := by ring
    _ ≤ 3/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
