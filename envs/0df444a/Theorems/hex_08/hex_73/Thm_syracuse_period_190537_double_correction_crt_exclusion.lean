-- Prove2me | Theorems.hex_08.hex_73.Thm_syracuse_period_190537_double_correction_crt_exclusion
-- name    : syracuse_period_190537_double_correction_crt_exclusion
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:23:04.628981+00:00
-- url     : https://prove2.me/theorems/0873a77f-0a95-51f8-b7df-67d652a8bb1b
-- title:
--   Chinese-remainder exclusion for pairs of Syracuse affine corrections at period 190537
-- statement:
--   For any pair of nonwrapping indices in the lower mechanical word of length 190537 and valuation sum 301994, the displayed affine correction sums cannot both vanish modulo 15661 and 714517.
-- source:
--   Modular companion to the anchored cycle-word exclusion https://prove2.me/theorems/e92fdaa0-a50e-577c-b509-a8e6a2575987.

import Mathlib.Data.ZMod.Basic

theorem syracuse_period_190537_double_correction_crt_exclusion (i j : ℕ) (hi : i+2 ≤ 190537) (hj : j+2 ≤ 190537) :
    let e := fun t : ℕ => (t+1)*301994/190537-t*301994/190537
    let corr₁ := fun t : ℕ => (3 : ZMod 15661)^(190537-2-t) * 2^(t*301994/190537) *
      (2^e (t+1) - 2^e t)
    let corr₂ := fun t : ℕ => (3 : ZMod 714517)^(190537-2-t) * 2^(t*301994/190537) *
      (2^e (t+1) - 2^e t)
    11080 + corr₁ i + corr₁ j = 0 → 483779 + corr₂ i + corr₂ j ≠ 0 := by sorry
