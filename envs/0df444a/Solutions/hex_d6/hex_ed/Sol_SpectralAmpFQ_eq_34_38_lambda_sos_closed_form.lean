-- Prove2me | solution 1 for SpectralAmpFQ.eq_34_38_lambda_sos_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:02.844019+00:00
-- url     : https://prove2.me/submissions/1f179042-777d-4049-9a26-df21db66d977

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

open SpectralAmpFQ

namespace SpectralAmpFQSol37

/-- Geometric sum `Σ_{r<m} 2^r = 2^m - 1`. -/
theorem geom_two (m : ℕ) : ∑ r ∈ Finset.range m, (2 : ℝ) ^ r = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- `(Ω^{1/3})² = Ω^{2/3}` for `Ω > 0`. -/
theorem cbrt_sq (Ω : ℝ) (hΩ : 0 < Ω) :
    (Ω ^ ((1 : ℝ) / 3)) ^ 2 = Ω ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hΩ.le]
  norm_num

/-- `√(2π²/Ω^{2/3}) = √2 π / Ω^{1/3}` for `Ω > 0`. -/
theorem sqrt_const (Ω : ℝ) (hΩ : 0 < Ω) :
    Real.sqrt (2 * Real.pi ^ 2 / Ω ^ ((2 : ℝ) / 3))
      = Real.sqrt 2 * Real.pi / Ω ^ ((1 : ℝ) / 3) := by
  have hc : 0 < Ω ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hΩ _
  have hnn : 0 ≤ Real.sqrt 2 * Real.pi / Ω ^ ((1 : ℝ) / 3) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) Real.pi_pos.le) hc.le
  have h : 2 * Real.pi ^ 2 / Ω ^ ((2 : ℝ) / 3)
      = (Real.sqrt 2 * Real.pi / Ω ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← cbrt_sq Ω hΩ, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h, Real.sqrt_sq hnn]

/-- Eq. (34): the LCU sum `λ_{T_{j,w}}` in closed form. -/
theorem lamTjw_closed (np : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) :
    lamTjw np Ω
      = Real.sqrt (2 * Real.pi ^ 2 / Ω ^ ((2 : ℝ) / 3)) * ((2 : ℝ) ^ (np - 1) - 1) := by
  unfold lamTjw cbrtVol
  rw [← Finset.mul_sum, geom_two, sqrt_const Ω hΩ]

/-- The square of `λ_{T_{j,w}}`: the square root disappears. -/
theorem lamTjw_sq (np : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) :
    lamTjw np Ω ^ 2
      = 2 * Real.pi ^ 2 / Ω ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ (np - 1) - 1) ^ 2 := by
  have hpos : 0 ≤ 2 * Real.pi ^ 2 / Ω ^ ((2 : ℝ) / 3) :=
    div_nonneg (by positivity) (Real.rpow_pos_of_pos hΩ _).le
  rw [lamTjw_closed np Ω hΩ, mul_pow, Real.sq_sqrt hpos]

/-- The grid size as a real number: `N^{1/3} - 1 = 2 (2^{n_p - 1} - 1)` for `n_p ≥ 1`. -/
theorem npGrid_cast (np : ℕ) (hnp : 1 ≤ np) :
    ((npGrid np : ℕ) : ℝ) - 1 = 2 * ((2 : ℝ) ^ (np - 1) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, np = k + 1 := ⟨np - 1, by omega⟩
  unfold npGrid
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.add_sub_cancel]
  push_cast
  ring

/-- Kinetic part of `λ_SOS`: `Σ_j Σ_w λ²_{T_{j,w}} = (6π²η/Ω^{2/3}) (2^{n_p-1} - 1)²`. -/
theorem kinetic_part (η np : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) :
    ∑ _j : Fin η, ∑ _w : Fin 3, lamTjw np Ω ^ 2
      = 6 * Real.pi ^ 2 * η / Ω ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ (np - 1) - 1) ^ 2 := by
  rw [lamTjw_sq np Ω hΩ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Potential part of `λ_SOS`: the constant `(η + Z)²` factors out of the sum over `G₀`. -/
theorem potential_part (η n : ℕ) (Ω Z : ℝ) :
    ∑ ν ∈ gridG0 n, Cnu Ω ν * ((η : ℝ) + Z) ^ 2
      = ((η : ℝ) + Z) ^ 2 * ∑ ν ∈ gridG0 n, Cnu Ω ν := by
  rw [← Finset.sum_mul, mul_comm]

/-- Outer part of `λ_SOS`: `η` identical copies of `Σ_{ν ∈ G₀} C_ν`. -/
theorem outer_part (η n : ℕ) (Ω : ℝ) :
    ∑ _j : Fin η, ∑ ν ∈ gridG0 n, Cnu Ω ν * (1 : ℝ) ^ 2
      = (η : ℝ) * ∑ ν ∈ gridG0 n, Cnu Ω ν := by
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end SpectralAmpFQSol37

theorem solution (η np : ℕ) (hnp : 1 ≤ np) (Ω : ℝ) (hΩ : 0 < Ω)
    (Ztot : ℝ) :
    lamTjw np Ω = Real.sqrt (2 * Real.pi ^ 2 / Ω ^ ((2 : ℝ) / 3)) * ((2 : ℝ) ^ (np - 1) - 1) ∧
    lamSOS η np Ω Ztot =
      6 * Real.pi ^ 2 * η / Ω ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ (np - 1) - 1) ^ 2
        + ((η : ℝ) + Ztot) ^ 2 * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν
        + (η : ℝ) * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν ∧
    lamSOS η np Ω Ztot =
      lamT η (npGrid np) Ω + (((η : ℝ) + Ztot) ^ 2 + η) * lamOut (npGrid np) Ω := by
  -- First equality of (38): evaluate the three parts of `λ_SOS` separately.
  have h2 : lamSOS η np Ω Ztot =
      6 * Real.pi ^ 2 * η / Ω ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ (np - 1) - 1) ^ 2
        + ((η : ℝ) + Ztot) ^ 2 * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν
        + (η : ℝ) * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν := by
    unfold lamSOS
    rw [SpectralAmpFQSol37.kinetic_part η np Ω hΩ, SpectralAmpFQSol37.potential_part,
      SpectralAmpFQSol37.outer_part]
  refine ⟨SpectralAmpFQSol37.lamTjw_closed np Ω hΩ, h2, ?_⟩
  -- Second equality of (38): `N^{1/3} - 1 = 2 (2^{n_p-1} - 1)` turns `λ_T` into the kinetic part.
  rw [h2]
  unfold lamT lamOut
  rw [SpectralAmpFQSol37.npGrid_cast np hnp]
  ring
