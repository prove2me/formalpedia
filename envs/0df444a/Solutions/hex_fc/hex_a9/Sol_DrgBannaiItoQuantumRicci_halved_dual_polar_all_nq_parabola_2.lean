-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.halved_dual_polar_all_nq_parabola
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:30:11.821157+00:00
-- url     : https://prove2.me/submissions/b560b30f-4ce4-4523-9394-f1c6577207a6

import Theorems.hex_78.hex_c0.Thm_DrgBannaiItoQuantumRicci_hdp_poly_id
import Theorems.hex_6b.hex_65.Thm_DrgBannaiItoQuantumRicci_hdp_step1_id
import Theorems.hex_72.hex_83.Thm_DrgBannaiItoQuantumRicci_hdp_step2_id
import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge
import Theorems.hex_0d.hex_23.Thm_DrgBannaiItoQuantumRicci_sq_nonneg_int

open DrgBannaiItoQuantumRicci

theorem solution (q X : Int) (hq : q ≥ 2) (hX : X ≥ q * q) :
    let k_num := q * ((q * q * X - 1) * (q * X - 1))
    let a1_num := q * q * (q + 1) * X - q * q * q - 2 * q + 1
    let c2 := (q * q + 1) * (q * q + q + 1)
    (2 * c2 - 4) * k_num > (q + 1) * (a1_num * a1_num) := by
  dsimp only
  have hq2 : q * q ≥ 4 := mul_ge_mul_of_ge hq hq (by omega) (by omega)
  have hq3 : q * q * q ≥ 8 := mul_ge_mul_of_ge hq2 hq (by omega) (by omega)
  have ha1_pos : q * q * (q + 1) * X - q * q * q - 2 * q + 1 ≥ 0 := by
    have hq4 : q * q * (q * q) ≥ 16 := mul_ge_mul_of_ge hq2 hq2 (by omega) (by omega)
    have hq2X : q * q * X ≥ q * q * (q * q) := mul_ge_mul_of_ge (by omega : q * q ≥ q * q) hX (by omega) (by omega)
    have h1 : q * q * (q + 1) * X ≥ q * q * (q * q) * 3 := by
      have hm : (q * q * X) * (q + 1) ≥ (q * q * (q * q)) * 3 :=
        mul_ge_mul_of_ge hq2X (by omega : q + 1 ≥ 3) (by omega) (by omega)
      have heq : q * q * (q + 1) * X = (q * q * X) * (q + 1) := by grind
      omega
    have h2 : q * q * (q * q) ≥ 2 * (q * q * q) := by
      have hm : (q * q * q) * q ≥ (q * q * q) * 2 := mul_ge_mul_of_ge (by omega : q * q * q ≥ q * q * q) hq (by omega) (by omega)
      have heq : q * q * (q * q) = (q * q * q) * q := by grind
      omega
    have h3 : q * q * q ≥ 4 * q := mul_ge_mul_of_ge hq2 (by omega : q ≥ q) (by omega) (by omega)
    omega
  have ha1_ub : q * q * (q + 1) * X - q * q * q - 2 * q + 1 < q * q * (q + 1) * X := by omega
  have hrhs_sq : (q * q * (q + 1) * X - q * q * q - 2 * q + 1) * (q * q * (q + 1) * X - q * q * q - 2 * q + 1)
                 ≤ (q * q * (q + 1) * X) * (q * q * (q + 1) * X) :=
    mul_ge_mul_of_ge (by omega) (by omega) ha1_pos ha1_pos
  have hrhs : (q + 1) * ((q * q * (q + 1) * X - q * q * q - 2 * q + 1) * (q * q * (q + 1) * X - q * q * q - 2 * q + 1))
              ≤ (q + 1) * ((q * q * (q + 1) * X) * (q * q * (q + 1) * X)) :=
    mul_ge_mul_of_ge (by omega : q + 1 ≥ q + 1) hrhs_sq (by omega) (sq_nonneg_int _)
  have h3X : 3 * X - 2 * q * q - 2 * q ≥ 0 := by
    have hq2_2q : q * q ≥ 2 * q := mul_ge_mul_of_ge hq (by omega : q ≥ q) (by omega) (by omega)
    have heq : 3 * X - 2 * q * q - 2 * q = 3 * (X - q * q) + (q * q - 2 * q) := by grind
    omega
  have hk_lb : 2 * ((q * q * X - 1) * (q * X - 1)) > (2 * q * q * q - 3) * (X * X) := by
    have hXpos : X * (3 * X - 2 * q * q - 2 * q) ≥ 0 := Int.mul_nonneg (by omega) h3X
    have heq : 2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X)
               = X * (3 * X - 2 * q * q - 2 * q) + 2 := by grind
    omega
  have hc2m2 : (q * q + 1) * (q * q + q + 1) - 2 ≥ 33 := by
    have hm : (q * q + 1) * (q * q + q + 1) ≥ 5 * 7 :=
      mul_ge_mul_of_ge (by omega : q * q + 1 ≥ 5) (by omega : q * q + q + 1 ≥ 7) (by omega) (by omega)
    omega
  have hpoly : ((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
               ≥ q * q * q * ((q + 1) * (q + 1) * (q + 1)) := by
    have hq2_2q : q * q ≥ 2 * q := mul_ge_mul_of_ge hq (by omega : q ≥ q) (by omega) (by omega)
    have hinner2 : q * q * (2 * (q * q) + q + 1) - 4 * q - 6 ≥ 2 * (q * q) := by
      have hm : q * q * (2 * (q * q) + q + 1) ≥ q * q * 11 :=
        mul_ge_mul_of_ge (by omega : q * q ≥ q * q) (by omega : 2 * (q * q) + q + 1 ≥ 11) (by omega) (by omega)
      omega
    have hbig : q * q * q * (q * q * (2 * (q * q) + q + 1) - 4 * q - 6) ≥ 8 * (2 * (q * q)) :=
      mul_ge_mul_of_ge hq3 hinner2 (by omega) (by omega)
    have heq := hdp_poly_id q
    omega
  have hstep1 : (2 * ((q * q + 1) * (q * q + q + 1)) - 4) * (q * ((q * q * X - 1) * (q * X - 1)))
                > ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X))) := by
    have hpos1 : q * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X)) > 0 :=
      Int.mul_pos (by omega) (by omega)
    have hpos2 : ((q * q + 1) * (q * q + q + 1) - 2) * (q * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X))) > 0 :=
      Int.mul_pos (by omega) hpos1
    have heq := hdp_step1_id q X
    omega
  have hstep2 : ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
                ≥ (q + 1) * ((q * q * (q + 1) * X) * (q * q * (q + 1) * X)) := by
    have hqX2 : q * (X * X) ≥ 0 := Int.mul_nonneg (by omega) (sq_nonneg_int X)
    have hmul : (((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
                 - q * q * q * ((q + 1) * (q + 1) * (q + 1))) * (q * (X * X)) ≥ 0 :=
      Int.mul_nonneg (by omega) hqX2
    have heq := hdp_step2_id q X
    omega
  omega
