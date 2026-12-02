-- Prove2me | solution 1 for IntMul.Kappa.fixed_exponent_parameterized_machine
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-02T16:08:22.861151+00:00
-- url     : https://prove2.me/submissions/3a6a4d91-9c68-4ccb-aec5-6fa8fd98a570
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_14.hex_ed.Thm_IntMul_Kappa_near_sqrt_log_vanishing
import Theorems.hex_44.hex_51.Thm_IntMul_Kappa_parameterized_lift_of_machine

open IntMul
open IntMul.Kappa

theorem solution :
    ∃ (U : MultitapeTM) (paramTape : Fin U.k),
      paramTape ≠ U.inTape ∧ paramTape ≠ U.outTape ∧
      (∀ p : List Bool, ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ,
        ParamMultipliesAt U paramTape p n T) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ p : List Bool, ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          ParamMultipliesAt U paramTape p n
            (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^
              ((1 / 2 : ℝ) + 1 / (j + 2)))) := by
  rcases near_sqrt_log_vanishing with ⟨M, δ, hMok, hδ, hMbound⟩
  rcases parameterized_lift_of_machine M hMok with
    ⟨U, τ, hτin, hτout, hcorrect, hsim⟩
  refine ⟨U, τ, hτin, hτout, hcorrect, ?_⟩
  intro j hj
  let θ : ℝ := (1 / 2 : ℝ) + 1 / ((j + 2 : ℕ) : ℝ)
  have hepspos : (0 : ℝ) < 1 / ((j + 2 : ℕ) : ℝ) := by positivity
  have hδevent : ∀ᶠ n : ℕ in Filter.atTop, δ n < 1 / ((j + 2 : ℕ) : ℝ) :=
    hδ.eventually (isOpen_Iio.mem_nhds hepspos)
  refine ⟨[], 1, by norm_num, ?_⟩
  filter_upwards [hδevent, hMbound, Filter.eventually_ge_atTop 1] with n hδn hMn hn
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    have := Real.log_nonneg hnreal
    linarith
  have he_le_theta : (1 / 2 : ℝ) + δ n ≤ θ := by
    dsimp [θ]
    linarith
  have hpow_le : (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) ≤
      (1 + Real.log (n : ℝ)) ^ θ :=
    Real.rpow_le_rpow_of_exponent_le hb he_le_theta
  have hbudget : (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) ≤
      (1 : ℝ) * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ θ := by
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hpow_le hnnonneg
    simpa [θ] using this
  have hparam := hsim n ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n)) hn hMn
  intro x y hx hy
  rcases hparam x y hx hy with ⟨t, ht, hhalt⟩
  exact ⟨t, ht.trans (by simpa [θ] using hbudget), hhalt⟩
