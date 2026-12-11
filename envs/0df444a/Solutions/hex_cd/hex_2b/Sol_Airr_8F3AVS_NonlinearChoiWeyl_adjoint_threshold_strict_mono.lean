-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.adjoint_threshold_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:38:17.338252+00:00
-- url     : https://prove2.me/submissions/ce9b6997-fc3a-4eff-be9c-0187df2a3fc9

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (n k1 k2 : Nat)
    (h1 : 1 ≤ k1) (h12 : k1 < k2) (h2 : k2 ≤ n * n) :
    (n * n - k1) * k2 > (n * n - k2) * k1 := by
  have hlhs : (n * n - k1) * k2 + k1 * k2 = n * n * k2 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hrhs : (n * n - k2) * k1 + k2 * k1 = n * n * k1 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2]
  have hmul : n * n * k2 > n * n * k1 := Nat.mul_lt_mul_of_pos_left h12 (by omega)
  have hcomm : k1 * k2 = k2 * k1 := Nat.mul_comm k1 k2
  omega
