-- Prove2me | solution 1 for ExponomialAssortment.FPTAS.claim_ec_4
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:07:38.316915+00:00
-- url     : https://prove2.me/submissions/81d551fa-2dfb-4d2d-92bb-12100516054e

import Definitions.hex_c8.hex_2d.Def_ExponomialAssortment_FPTAS_Rounding

open ExponomialAssortment.FPTAS

noncomputable def I0 : Instance 2 := ⟨1, ![257/256, 0], ![0, 0]⟩

lemma no_round (I : Instance 2) (h0 : I.price 0 = 257/256) (h1 : I.price 1 = 0)
    (η : ℝ) (hη : η = 1/8) (a : ℝ) : ¬ Round I η (257/256) a := by
  rintro ⟨hg, hle, -⟩
  rcases hg with rfl | ⟨k, rfl, -, hk⟩
  · norm_num at hle
  · have hpm : pmax I ≤ 257/256 := by
      unfold pmax
      apply Finset.sup'_le
      intro b hb
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hb
      obtain ⟨i, rfl⟩ := hb
      fin_cases i <;> simp [h0, h1] <;> norm_num
    have hth : theta 2 η = 1/128 := by subst hη; unfold theta; norm_num
    rw [hth] at hle hk
    have heq : ((1:ℝ) + 1/128) ^ k = 257/256 := le_antisymm (hk.trans hpm) hle
    rcases le_or_gt k 0 with hk0 | hk0
    · have : ((1:ℝ) + 1/128) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk0
      rw [heq] at this; norm_num at this
    · have h2 : (1:ℝ) ≤ ((1:ℝ) + 1/128) ^ (k - 1) := one_le_zpow₀ (by norm_num) (by omega)
      have h3 : ((1:ℝ) + 1/128) ^ k = ((1:ℝ) + 1/128) ^ (k - 1) * (1 + 1/128) := by
        rw [← zpow_add_one₀ (by norm_num)]; congr 1; ring
      rw [h3] at heq
      nlinarith

lemma I0_valid : Valid I0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [I0] <;> norm_num
  · simp [I0]
  · intro i j _; simp [I0]
    fin_cases i <;> fin_cases j <;> simp
  · exact ⟨0, by simp [I0]⟩
  · intro i; fin_cases i <;> simp [I0]

lemma no_traj (I : Instance 2) (h0 : I.price 0 = 257/256) (h1 : I.price 1 = 0)
    (η : ℝ) (hη : η = 1/8) (a : ℕ → ℝ) : ¬ AverageTrajectory I η Finset.univ a := by
  rintro ⟨ha0, h⟩
  have := h 0 (by decide)
  simp only [Finset.mem_univ, if_true] at this
  have hp : prefixSet (Finset.univ : Finset (Fin 2)) (0 : Fin 2).val = ∅ := by
    unfold prefixSet; ext j; simp
  rw [hp] at this
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add, div_one] at this
  rw [h0] at this
  exact no_round I h0 h1 η hη _ this

lemma I0_feas : Feasible I0 2 Finset.univ := ⟨Finset.mem_univ _, by simp⟩

lemma rev_nonneg (S : Finset (Fin 2)) : 0 ≤ revenue I0 S := by
  unfold revenue
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · fin_cases i <;> simp [I0] <;> norm_num
  · unfold probability; split_ifs
    · exact ENNReal.toReal_nonneg

lemma I0_opt : Optimal I0 2 Finset.univ := by
  refine ⟨I0_feas, ?_⟩
  rintro T ⟨hT, -⟩
  have : T = {1} ∨ T = Finset.univ := by
    revert T; decide
  rcases this with rfl | rfl
  · have : revenue I0 {1} = 0 := by simp [revenue, I0]
    rw [this]; exact rev_nonneg _
  · exact le_refl _

theorem solution : ¬ ∀ (n : ℕ) (I : Instance n) (hI : Valid I) (C : ℕ)
    (hC : 1 ≤ C ∧ C ≤ n) (η : ℝ) (hη : 0 < η) (hp : ∃ i, 0 < I.price i)
    (T : Finset (Fin n)) (hT : Optimal I C T),
    ∃ v, RoundedScore I η false T v ∧ (1 - η) * revenue I T ≤ v := by
  intro h
  obtain ⟨v, ⟨a, ha, -⟩, -⟩ := h 2 I0 I0_valid 2 ⟨by norm_num, le_refl _⟩ (1/8) (by norm_num)
    ⟨0, by simp [I0]⟩ Finset.univ I0_opt
  exact no_traj I0 (by simp [I0]) (by simp [I0]) _ rfl a ha
