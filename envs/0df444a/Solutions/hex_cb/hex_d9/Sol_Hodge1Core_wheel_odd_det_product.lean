-- Prove2me | solution 1 for Hodge1Core.wheel_odd_det_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:19:33.911325+00:00
-- url     : https://prove2.me/submissions/4d07ed31-5707-45e0-ad68-d58a1b4ab8d5

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    Nat.gcd (n + 1) (luc n) * (luc n * luc n * luc n) * (((n + 1) * luc n) / Nat.gcd (n + 1) (luc n))
      = (n + 1) * (luc n * luc n * luc n * luc n) := by
  have hd : Nat.gcd (n + 1) (luc n) ∣ (n + 1) * luc n :=
    Nat.dvd_trans (Nat.gcd_dvd_left (n + 1) (luc n)) (Nat.dvd_mul_right (n + 1) (luc n))
  have h1 : Nat.gcd (n + 1) (luc n) * (((n + 1) * luc n) / Nat.gcd (n + 1) (luc n)) = (n + 1) * luc n :=
    Nat.mul_div_cancel' hd
  calc
    Nat.gcd (n + 1) (luc n) * (luc n * luc n * luc n) * (((n + 1) * luc n) / Nat.gcd (n + 1) (luc n))
        = (Nat.gcd (n + 1) (luc n) * (((n + 1) * luc n) / Nat.gcd (n + 1) (luc n))) * (luc n * luc n * luc n) := by
            ac_rfl
    _ = ((n + 1) * luc n) * (luc n * luc n * luc n) := by rw [h1]
    _ = (n + 1) * (luc n * luc n * luc n * luc n) := by ac_rfl
