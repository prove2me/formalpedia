-- Prove2me | solution 2 for YM192Core.thm3_casimir_exterior_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:43:22.417479+00:00
-- url     : https://prove2.me/submissions/133c33e0-7b88-43ca-97c1-1481d7fd99ad

import Theorems.hex_02.hex_a6.Thm_YM192Core_add_four_swap
import Theorems.hex_f5.hex_e5.Thm_YM192Core_left_distrib_c
import Theorems.hex_ab.hex_57.Thm_YM192Core_mul_assoc_c
import Theorems.hex_51.hex_8c.Thm_YM192Core_right_distrib_c

open YM192Core

theorem solution (r d : Nat) :
    r * d * (r + d + 1) + r * (r * (r + d)) + r * r
      = r * ((r + d) * (r + d)) + r * (r + d) :=
  let S := r + d
  have hL : r * d * (S + 1) = r * (d * S) + r * d :=
    calc r * d * (S + 1)
      _ = r * d * S + r * d := rfl
      _ = r * (d * S) + r * d := congrArg (· + r * d) (mul_assoc_c r d S)
  have hR1 : r * (S * S) = r * (r * S) + r * (d * S) :=
    calc r * (S * S)
      _ = r * (r * S + d * S) := congrArg (r * ·) (right_distrib_c r d S)
      _ = r * (r * S) + r * (d * S) := left_distrib_c r (r * S) (d * S)
  have hR2 : r * S = r * r + r * d := left_distrib_c r r d
  calc r * d * (S + 1) + r * (r * S) + r * r
    _ = ((r * (d * S) + r * d) + r * (r * S)) + r * r := congrArg (fun x => (x + r * (r * S)) + r * r) hL
    _ = (r * (r * S) + r * (d * S)) + (r * r + r * d) := add_four_swap (r * (d * S)) (r * d) (r * (r * S)) (r * r)
    _ = r * (S * S) + r * S := Eq.trans (congrArg (· + (r * r + r * d)) hR1.symm) (congrArg (r * (S * S) + ·) hR2.symm)
