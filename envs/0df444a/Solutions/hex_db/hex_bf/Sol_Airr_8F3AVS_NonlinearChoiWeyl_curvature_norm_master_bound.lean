-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.curvature_norm_master_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:39:30.50559+00:00
-- url     : https://prove2.me/submissions/ffefd295-058e-4e9a-830f-80067fd1c6ae

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem solution (R D s t : Int)
    (hR : R ≥ 2) (hD : D > 0) (hs : s ≤ D) (ht : R * t ≥ s) :
    R * (D + s - 2 * t) ≤ 2 * (R - 1) * D ∧ 2 * (R - 1) * D < 2 * R * D := by
  have h1 : (R - 2) * s ≤ (R - 2) * D := Int.mul_le_mul_of_nonneg_left hs (by omega)
  have h2 : R * (D + s - 2 * t) = R * D + (R - 2) * s - 2 * (R * t - s) := by grind
  have h3 : 2 * (R - 1) * D = R * D + (R - 2) * D := by grind
  have h4 : 2 * (R * t - s) ≥ 0 := by omega
  constructor
  · omega
  · have h5 : 2 * R * D - 2 * (R - 1) * D = 2 * D := by grind
    omega
