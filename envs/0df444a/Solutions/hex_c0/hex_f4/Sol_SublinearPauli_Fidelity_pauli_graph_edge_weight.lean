-- Prove2me | solution 1 for SublinearPauli.Fidelity.pauli_graph_edge_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:09:00.149854+00:00
-- url     : https://prove2.me/submissions/d54bc550-2e6c-45a8-ac80-55ffb9c10afc

import Mathlib
import Theorems.hex_3d.hex_7f.Thm_SublinearPauli_Fidelity_edge_weight_hypercontractive
import Theorems.hex_4a.hex_e8.Thm_SublinearPauli_Fidelity_pauli_coefficient_constraints
import Theorems.hex_68.hex_35.Thm_SublinearPauli_Fidelity_density_argmax

open ClassicalShadow.Linear SublinearPauli.Fidelity

lemma ewAuxB_coeff_cont {N : ℕ} (Q : PauliString N) : Continuous fun ρ : Op N => coeff ρ Q := by
  unfold coeff DirectFidelity.State.chi
  exact (Complex.continuous_re.comp
    ((continuous_id.matrix_mul continuous_const).matrix_trace)).div_const _

lemma ewAuxB_energyE_cont {N : ℕ} (γ : ℝ) (hγ : 0 ≤ γ) :
    Continuous fun ρ : Op N => energyE γ ρ := by
  unfold energyE
  refine continuous_finsetSum _ fun Q _ => continuous_finsetSum _ fun Q' _ => ?_
  by_cases h : Compatible Q Q'
  · simp only [h, if_true]
    have hp : 0 ≤ 2 / (1 + γ) := by positivity
    exact (((ewAuxB_coeff_cont Q).abs.rpow_const fun _ => Or.inr hp).mul
      ((ewAuxB_coeff_cont Q').abs.rpow_const fun _ => Or.inr hp)).div_const _
  · simp only [h, if_false]
    exact continuous_const

lemma ewAuxB_lam_pos : 0 < lam := by unfold lam; positivity

lemma ewAuxB_sqrt (N : ℕ) : 1 / Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ (-((N : ℝ) / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_neg
    (by norm_num), one_div]
  congr 2
  ring

lemma ewAuxB_exp (N : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam))) *
        (((2 : ℝ) ^ (-((N : ℝ) / 2))) ^ (2 * (1 + lam) / (1 + γ) - 2)) ^ (2 / (1 + lam)) =
      (4 : ℝ) ^ ((N : ℝ) * ((lam * γ - 1) / ((1 + lam) * (1 + γ)))) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hl : (1 + lam) ≠ 0 := by have := ewAuxB_lam_pos; positivity
  have hg : (1 + γ) ≠ 0 := by positivity
  rw [h4, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_add (by norm_num)]
  congr 1
  field_simp
  ring

theorem solution {N : ℕ} (γ : ℝ) (hγ0 : 0 ≤ γ) (hγlam : γ ≤ lam) :
    ∃ m : ℝ,
      IsGreatest {v : ℝ | ∃ ρ : Op N, WildeQIT.IsDensityOperator ρ ∧ v = energyE γ ρ} m ∧
        m ≤ (4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam * γ - 1) / ((1 + lam) * (1 + γ)))) := by
  obtain ⟨σ, hσ, hmax⟩ := density_argmax (fun ρ => energyE γ ρ) (ewAuxB_energyE_cont γ hγ0)
  refine ⟨energyE γ σ, ⟨⟨σ, hσ, rfl⟩, ?_⟩, ?_⟩
  · rintro v ⟨ρ, hρ, rfl⟩
    exact hmax ρ hρ
  · have hE := edge_weight_hypercontractive σ γ hγ0
    obtain ⟨hinf, h2⟩ := pauli_coefficient_constraints σ hσ
    have hlam0 := ewAuxB_lam_pos
    set a : ℝ := 2 * (1 + lam) / (1 + γ) with ha
    set D : ℝ := 1 / Real.sqrt ((2 : ℝ) ^ N) with hD
    have hD0 : 0 ≤ D := by positivity
    have ha2 : 0 ≤ a - 2 := by
      have : a - 2 = 2 * (lam - γ) / (1 + γ) := by rw [ha]; field_simp; ring
      rw [this]; apply div_nonneg <;> linarith
    have hterm : ∀ Q, |coeff σ Q| ^ a ≤ coeff σ Q ^ 2 * D ^ (a - 2) := by
      intro Q
      have hsplit : |coeff σ Q| ^ a = |coeff σ Q| ^ (2 : ℝ) * |coeff σ Q| ^ (a - 2) := by
        rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]
        congr 1; ring
      rw [hsplit, Real.rpow_two, sq_abs]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hinf Q) ha2)
        (sq_nonneg _)
    have hsum2 : ∑ Q : PauliString N, coeff σ Q ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ∑ Q : PauliString N, coeff σ Q ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sq_sqrt hnn]
      nlinarith [Real.sqrt_nonneg (∑ Q : PauliString N, coeff σ Q ^ 2)]
    have hS : ∑ Q : PauliString N, |coeff σ Q| ^ a ≤ D ^ (a - 2) := by
      calc ∑ Q : PauliString N, |coeff σ Q| ^ a
          ≤ ∑ Q : PauliString N, coeff σ Q ^ 2 * D ^ (a - 2) := Finset.sum_le_sum fun Q _ => hterm Q
        _ = (∑ Q : PauliString N, coeff σ Q ^ 2) * D ^ (a - 2) := by rw [Finset.sum_mul]
        _ ≤ 1 * D ^ (a - 2) :=
          mul_le_mul_of_nonneg_right hsum2 (Real.rpow_nonneg hD0 _)
        _ = D ^ (a - 2) := one_mul _
    have hS0 : 0 ≤ ∑ Q : PauliString N, |coeff σ Q| ^ a :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    have hpow : (∑ Q : PauliString N, |coeff σ Q| ^ a) ^ (2 / (1 + lam)) ≤
        (D ^ (a - 2)) ^ (2 / (1 + lam)) := Real.rpow_le_rpow hS0 hS (by positivity)
    calc energyE γ σ
        ≤ (4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam))) *
          (∑ Q : PauliString N, |coeff σ Q| ^ a) ^ (2 / (1 + lam)) := hE
      _ ≤ (4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam))) *
          (D ^ (a - 2)) ^ (2 / (1 + lam)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by
        rw [mul_assoc, hD, ewAuxB_sqrt, ha, ewAuxB_exp N γ hγ0]
