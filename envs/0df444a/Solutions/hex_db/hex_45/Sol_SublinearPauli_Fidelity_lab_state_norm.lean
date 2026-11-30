-- Prove2me | solution 1 for SublinearPauli.Fidelity.lab_state_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:14:29.515705+00:00
-- url     : https://prove2.me/submissions/c2661aa9-0b14-4214-96ab-ec58e0d34c4a

import Mathlib
import Theorems.hex_d8.hex_18.Thm_SublinearPauli_Fidelity_lab_norm_counting
import Theorems.hex_1c.hex_6c.Thm_SublinearPauli_Fidelity_depolarized_purity
import Theorems.hex_68.hex_35.Thm_SublinearPauli_Fidelity_density_argmax
import Theorems.hex_4a.hex_e8.Thm_SublinearPauli_Fidelity_pauli_coefficient_constraints

open ClassicalShadow.Linear SublinearPauli.Fidelity

lemma l4Aux_coeff_cont {N : ℕ} (Z : PauliString N) : Continuous fun σ : Op N => coeff σ Z := by
  unfold coeff DirectFidelity.State.chi
  refine Continuous.div_const ?_ _
  exact Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)

lemma l4Aux_cont {N : ℕ} (γ : ℝ) (hγ1 : γ < 1) : Continuous fun σ : Op N => energyW γ σ := by
  unfold energyW
  have hpos : 0 < 2 / (1 - γ) := by apply div_pos <;> linarith
  refine continuous_finsetSum _ fun Q _ => continuous_finsetSum _ fun Q' _ => ?_
  split_ifs
  · refine Continuous.div_const ?_ _
    exact ((l4Aux_coeff_cont _).abs).rpow_const fun _ => Or.inr hpos.le
  · exact continuous_const

lemma l4Aux_bound {N : ℕ} (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : Op N)
    (hσ : WildeQIT.IsDensityOperator σ) :
    energyW γ σ ≤ (2 : ℝ) ^ ((N : ℝ) * ((1 - 2 * γ) / (1 - γ))) := by
  have h1γ : 0 < 1 - γ := by linarith
  set a : ℝ := 2 * γ / (1 - γ) with ha
  have ha0 : 0 ≤ a := by positivity
  set s : ℝ := (2 : ℝ) ^ (-((N : ℝ) / 2)) with hs
  have hs_eq : 1 / Real.sqrt ((2 : ℝ) ^ N) = s := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_neg (by norm_num), one_div]
    congr 2; ring
  have hcoef := (pauli_coefficient_constraints σ hσ).1
  -- termwise bound
  have hterm : ∀ Z : PauliString N, |coeff σ Z| ^ (2 / (1 - γ)) ≤
      (2 : ℝ) ^ (-((N : ℝ) / 2) * a) * coeff σ Z ^ 2 := by
    intro Z
    have habs : 0 ≤ |coeff σ Z| := abs_nonneg _
    have hsplit : (2 : ℝ) / (1 - γ) = 2 + a := by rw [ha]; field_simp; ring
    rw [hsplit, Real.rpow_add' habs (show (2 : ℝ) + a ≠ 0 by positivity), Real.rpow_two, sq_abs,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (coeff σ Z))
    have hle : |coeff σ Z| ≤ s := hs_eq ▸ hcoef Z
    calc |coeff σ Z| ^ a ≤ s ^ a := Real.rpow_le_rpow habs hle ha0
      _ = (2 : ℝ) ^ (-((N : ℝ) / 2) * a) := by rw [hs, ← Real.rpow_mul (by norm_num)]
  have hdp := depolarized_purity σ hσ (1 / 5) (by norm_num) (by norm_num)
  rw [lab_norm_counting]
  have hsum : ∑ Z : PauliString N, |coeff σ Z| ^ (2 / (1 - γ)) / (5 : ℝ) ^ weight Z ≤
      (2 : ℝ) ^ (-((N : ℝ) / 2) * a) * ((3 / 5 : ℝ) ^ N) := by
    calc ∑ Z : PauliString N, |coeff σ Z| ^ (2 / (1 - γ)) / (5 : ℝ) ^ weight Z
        ≤ ∑ Z : PauliString N, (2 : ℝ) ^ (-((N : ℝ) / 2) * a) * ((1 / 5 : ℝ) ^ weight Z * coeff σ Z ^ 2) := by
          refine Finset.sum_le_sum fun Z _ => ?_
          rw [div_eq_mul_inv, ← inv_pow, ← one_div]
          have h5 : 0 ≤ (1 / 5 : ℝ) ^ weight Z := by positivity
          nlinarith [hterm Z]
      _ = (2 : ℝ) ^ (-((N : ℝ) / 2) * a) *
            ∑ Z : PauliString N, (1 / 5 : ℝ) ^ weight Z * coeff σ Z ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (-((N : ℝ) / 2) * a) * ((3 / 5 : ℝ) ^ N) := by
          refine mul_le_mul_of_nonneg_left (le_trans hdp (le_of_eq ?_)) (by positivity)
          norm_num
  calc (10 / 3 : ℝ) ^ N * ∑ Z : PauliString N, |coeff σ Z| ^ (2 / (1 - γ)) / (5 : ℝ) ^ weight Z
      ≤ (10 / 3 : ℝ) ^ N * ((2 : ℝ) ^ (-((N : ℝ) / 2) * a) * ((3 / 5 : ℝ) ^ N)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (-((N : ℝ) / 2) * a) := by
        rw [Real.rpow_natCast]
        rw [show (2 : ℝ) ^ N = (10 / 3 : ℝ) ^ N * (3 / 5) ^ N by rw [← mul_pow]; norm_num]
        ring
    _ = (2 : ℝ) ^ ((N : ℝ) * ((1 - 2 * γ) / (1 - γ))) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        rw [ha]
        field_simp
        ring

theorem solution {N : ℕ} (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ m : ℝ,
      IsGreatest {v : ℝ | ∃ σ : Op N, WildeQIT.IsDensityOperator σ ∧ v = energyW γ σ} m ∧
        m ≤ (2 : ℝ) ^ ((N : ℝ) * ((1 - 2 * γ) / (1 - γ))) := by
  obtain ⟨σ, hσ, hmax⟩ := density_argmax (fun σ : Op N => energyW γ σ) (l4Aux_cont γ hγ1)
  refine ⟨energyW γ σ, ⟨⟨σ, hσ, rfl⟩, ?_⟩, l4Aux_bound γ hγ0 hγ1 σ hσ⟩
  rintro v ⟨τ, hτ, rfl⟩
  exact hmax τ hτ
