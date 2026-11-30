-- Prove2me | solution 1 for Nikodym.Scaffold.card_traceFiber_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:50:05.851137+00:00
-- url     : https://prove2.me/submissions/aeec7079-b3f5-4300-a288-68747fef9d5c

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Theorems.hex_92.hex_db.Thm_Nikodym_Params_M_ge_half_rpow
import Theorems.hex_47.hex_f0.Thm_Nikodym_Params_M_le_rpow
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le
import Theorems.hex_b1.hex_d7.Thm_Nikodym_Params_one_le_q_of_threshold
import Theorems.hex_25.hex_53.Thm_Nikodym_Params_two_le_rpow_M


set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
omit [CommRing R]
namespace Nikodym.Scaffold
theorem _root_.solution (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : 2 ^ (n * 2 ^ k) ≤ q) (hγ : 0 < γ) {A : Finset R}
    (hA : (γ * Params.M n q / (Fintype.card ι * K₀)) ^ Fintype.card ι /
      ((2 * Fintype.card ι + 1) * (γ * Params.M n q)) ≤ (A.card : ℝ)) :
    (γ / (2 * n * K₀)) ^ n / ((2 * n + 1) * γ) * (q : ℝ) ^ (1 - 1 / (n : ℝ)) ≤ (A.card : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have hn0 : n ≠ 0 := Params.ne_zero_of_one_le hn
  have hq1 : 1 ≤ q := Params.one_le_q_of_threshold (h := k + 1) hq
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.succ_le_iff.mp hq1)
  rw [hcard] at hA
  set r : ℝ := (q : ℝ) ^ (1 / (n : ℝ)) with hr
  have hr2 : 2 ≤ r := Params.two_le_rpow_M (n := n) (q := q) (h := k + 1) hn (by omega) hq
  have hr0 : 0 < r := by linarith
  have hMr : r / 2 ≤ (Params.M n q : ℝ) :=
    Params.M_ge_half_rpow (n := n) (q := q) (h := k + 1) hn (by omega) hq
  have hrM : (Params.M n q : ℝ) ≤ r := Params.M_le_rpow
  have hM0 : (0 : ℝ) < Params.M n q := by linarith
  have hrn : r ^ n = q := by
    rw [hr, one_div]
    exact rpow_inv_natCast_pow (Nat.cast_nonneg q) hn0
  have hqr : (q : ℝ) ^ (1 - 1 / (n : ℝ)) = q / r := by
    rw [rpow_sub hq0, rpow_one]
  -- the key comparison `M^n / M ≥ (r/2)^n / r`
  have hkey : (r / 2) ^ n / r ≤ (Params.M n q : ℝ) ^ n / Params.M n q :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hMr n) hM0 hrM
  calc (γ / (2 * n * K₀)) ^ n / ((2 * n + 1) * γ) * (q : ℝ) ^ (1 - 1 / (n : ℝ))
      = (γ / (n * K₀)) ^ n / ((2 * n + 1) * γ) * ((r / 2) ^ n / r) := by
        rw [hqr, ← hrn, show γ / (2 * n * K₀) = γ / (n * K₀) / 2 by ring, div_pow r,
          div_pow (γ / (n * K₀))]
        ring
    _ ≤ (γ / (n * K₀)) ^ n / ((2 * n + 1) * γ) * ((Params.M n q : ℝ) ^ n / Params.M n q) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (γ * Params.M n q / (n * K₀)) ^ n / ((2 * n + 1) * (γ * Params.M n q)) := by
        rw [div_pow, div_pow, mul_pow]
        field_simp
        ring
    _ ≤ (A.card : ℝ) := hA
end Nikodym.Scaffold
