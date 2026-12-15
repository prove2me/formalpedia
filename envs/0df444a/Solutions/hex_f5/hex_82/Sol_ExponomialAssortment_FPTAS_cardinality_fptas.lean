-- Prove2me | solution 1 for ExponomialAssortment.FPTAS.cardinality_fptas
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:07:37.924062+00:00
-- url     : https://prove2.me/submissions/d909bcfb-4044-4b31-a0e5-686ae49c3c55

import Definitions.hex_7d.hex_dc.Def_ExponomialAssortment_FPTAS_Computation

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

lemma no_path (I : Instance 2) (h0 : I.price 0 = 257/256) (h1 : I.price 1 = 0)
    (ho : I.outside = 1)
    (η : ℝ) (hη : η = 1/8) (C : ℕ) (l : Fin 2) :
    ∀ s T v, Path I C η true true true l (some 0) s T v → s = ⟨0, 0, 0, 0⟩ → T = ∅ := by
  intro s T v h hs
  cases h with
  | stop s h => rfl
  | move s t pick r v S hi hp hst ht =>
    subst hs
    obtain ⟨hi', hti, htu, hpick⟩ := hst
    cases pick
    · simp at hpick
    · simp only [if_true] at hpick
      obtain ⟨-, -, -, hr⟩ := hpick
      simp at hr
      rw [h0] at hr
      exact absurd hr (no_round I h0 h1 η hη _)

lemma no_pruned (I : Instance 2) (h0 : I.price 0 = 257/256) (h1 : I.price 1 = 0)
    (ho : I.outside = 1)
    (η : ℝ) (hη : η = 1/8) (C : ℕ) (l : Fin 2) (S : Finset (Fin 2)) (v : ℝ) :
    ¬ PrunedRun I C η l 0 S v := by
  rintro ⟨-, hf, T, hT, rfl⟩
  have hin : initial I η 0 = ⟨0, 0, 0, 0⟩ := by
    unfold initial; rw [dif_neg]; · rfl
    rw [ho]; decide
  have hsel : initialSelection I 0 = ∅ := by
    unfold initialSelection; rw [if_neg]; rw [ho]; decide
  have := no_path I h0 h1 ho η hη C l _ _ _ hT hin
  rw [this, hsel] at hf
  simp at hf

theorem solution : ¬ (Normalization ∧
    (∀ (n : ℕ) (I : Instance n), Valid I → ∀ C, 1 ≤ C → C ≤ n →
      ∀ η : ℝ, 0 < η → (∃ i, 0 < I.price i) →
      ∀ l f, bestSingle I η l →
      ∀ T w, RoundedOptimal I C η true T w → firstProduct I T f →
      ∀ S v, PrunedOptimal I C η l f S v →
      ∀ O, Optimal I C O → (1 - η)^4 * revenue I O ≤ revenue I S) ∧
    (∀ (n : ℕ) (I : Instance n), Valid I → ∀ C, 1 ≤ C → C ≤ n →
      ∀ ε : ℝ, 0 < ε → ∃ S, SchemeOutput I C ε S ∧ RevenueGuarantee I C ε S) ∧
    ∃ (M : BinaryMachine) (c d : ℕ), 0 < c ∧ ∀ q : RationalInput,
      InputValid q → ∃ (S : Finset (Fin q.n)) (t : ℕ),
        MachineRuns M (encodeInput q) (encodeSet S) t ∧ t ≤ HeadlineBound c d q ∧
        EncodedSchemeOutput q S ∧ q.outside ∈ S ∧ S.card ≤ q.capacity ∧
        ∀ T : Finset (Fin q.n), q.outside ∈ T → T.card ≤ q.capacity →
          (1 - (q.accuracy : ℝ)) * inputRevenue q T ≤ inputRevenue q S ∧
          ((q.accuracy : ℝ) < 1 →
            (1 - (q.accuracy : ℝ) / 4)^4 * inputRevenue q T ≤ inputRevenue q S)) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨S, hS, -⟩ := h 2 I0 I0_valid 2 (by norm_num) (le_refl _) (1/2) (by norm_num)
  unfold SchemeOutput at hS
  rw [if_neg] at hS
  · obtain ⟨l, -, cand, vals, hc, -⟩ := hS
    exact no_pruned I0 (by simp [I0]) (by simp [I0]) rfl _ (by norm_num) 2 l _ _
      (hc 0 (by simp [I0])).1
  · rintro (h1 | h2 | h3)
    · norm_num at h1
    · norm_num at h2
    · have := h3 0; simp [I0] at this
