-- Prove2me | solution 1 for GRH.primitive_nonprincipal_damped_prime_mass_lower_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:39:09.994409+00:00
-- url     : https://prove2.me/submissions/f13d4f8d-19c9-410d-933f-5bd3bef4e2e2

import Theorems.hex_69.hex_18.Thm_GRH_prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff
import Theorems.hex_c4.hex_a7.Thm_GRH_nonprincipal_damped_prime_mass_tracks_corrected_ramp
import Theorems.hex_67.hex_6d.Thm_GRH_damped_prime_mass_has_uniform_finite_cutoff
import Theorems.hex_67.hex_aa.Thm_GRH_primitive_nonprincipal_ordinary_prime_prefix_average_lower_windows
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology


theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          let u := ((k:ℝ)^2)⁻¹
          let N := k^(12*k^2);
          -(C*(k:ℝ)^θ) ≤ ∑ n ∈ range (N+1), (if n.Prime then Real.log n else 0) *
            (χ (n:ZMod q)).re * (n:ℝ)^(-u) / n * (min n k : ℕ) := by
  intro q _ χ hp hn θ hθ hmax
  obtain ⟨a,E,ha,hE,_,hav⟩ := GRH.prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff q χ hn
  obtain ⟨D,hD,htr⟩ := GRH.nonprincipal_damped_prime_mass_tracks_corrected_ramp q χ hn
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hav.and htr)
  obtain ⟨δ,C,hδ,hC,hwin⟩ := GRH.primitive_nonprincipal_ordinary_prime_prefix_average_lower_windows q χ hp hn θ hθ hmax
  refine ⟨δ,C+D+E+4,hδ,by positivity,?_⟩
  intro K₀
  obtain ⟨K,hK₀,hK,hvals⟩ := hwin (max K₀ (max B 2))
  refine ⟨K,(le_max_left ..).trans hK₀,hK,?_⟩
  intro j hj hlast
  let k := j^4
  have hjk : j ≤ k := Nat.le_self_pow (by decide) _
  have hbk : B ≤ k := (le_max_left B 2).trans ((le_max_right ..).trans (hK₀.trans (hj.trans hjk)))
  have hk : 2 ≤ k := (le_max_right B 2).trans ((le_max_right ..).trans (hK₀.trans (hj.trans hjk)))
  let b (n : ℕ) := (χ (n:ZMod q)).re
  have hb (n : ℕ) : |b n| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  obtain ⟨av,_,tr⟩ := hB k hbk
  have ft := (GRH.damped_prime_mass_has_uniform_finite_cutoff k hk b hb).2.2
  have low := hvals j hj hlast
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hpow : Real.sqrt (k:ℝ) ≤ (k:ℝ)^θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hθ.le
  have hkθ : 1 ≤ (k:ℝ)^θ := Real.one_le_rpow hk1 (by linarith)
  have err (X : ℝ) (hX : 0≤X) : X/(k:ℝ) ≤ X*(k:ℝ)^θ :=
    (div_le_self hX hk1).trans (le_mul_of_one_le_right hX hkθ)
  dsimp only at av tr ft low ⊢
  dsimp only [b] at ft
  change -((C+D+E+4)*(k:ℝ)^θ) ≤ _
  linarith only [(abs_le.mp av).2,(abs_le.mp tr).1,(abs_le.mp ft).2,low,
    mul_le_mul_of_nonneg_left hpow hD,err E hE,err 4 (by norm_num)]
