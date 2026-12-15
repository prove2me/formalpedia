-- Prove2me | solution 1 for ExponomialAssortment.FPTAS.theorem_5
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:07:37.886217+00:00
-- url     : https://prove2.me/submissions/12d89ac2-6ada-485a-810d-8855b5f7b120

import Definitions.hex_7d.hex_dc.Def_ExponomialAssortment_FPTAS_Computation

open ExponomialAssortment.FPTAS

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

def q0 : RationalInput := ⟨2, 1, ![257/256, 0], ![0, 0], 1, 2, 1/8⟩

theorem solution : ¬ ((∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (I : Instance n), Valid I →
      ∀ C, 2 ≤ C → C ≤ n → ∀ η : ℝ, 0 < η → (∃ i, 0 < I.price i) →
      ∀ l f, bestSingle I η l → f ≠ I.outside →
      Set.Finite {s | Reachable I C η l f s ∧ Profitable I η l s} ∧
      (Nat.card {s // Reachable I C η l f s ∧ Profitable I η l s} : ℝ) ≤
        K * n^6 / η^2 * (Real.log (n * pmax I / pmin I))^2) ∧
    ∃ (M : BinaryMachine) (c d : ℕ), 0 < c ∧
      ∀ q : RationalInput, NormalInput q → 2 ≤ q.capacity →
      (∃ i, 0 < q.price i) → ∀ f : Fin q.n, f ≠ q.outside →
      ∃ (S : Finset (Fin q.n)) (a : ExactExpr) (t : ℕ) (l : Fin q.n),
        MachineRuns M (encodeInput q ++ encodeNat f.val)
          (encodeSet S ++ encodeExpr a) t ∧ t ≤ EvaluationBound c d q ∧
        bestSingle q.model q.accuracy l ∧
        PrunedOptimal q.model q.capacity q.accuracy l f S a.eval) := by
  rintro ⟨-, M, c, d, -, h⟩
  have hn : NormalInput q0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
    · intro i; fin_cases i <;> simp [q0] <;> norm_num
    · simp [q0]
    · simp [q0]
    · simp [q0]
    · simp [q0]
    · simp [q0]
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [q0, RationalInput.model] <;> norm_num
      · simp [q0, RationalInput.model]
      · intro i j _
        fin_cases i <;> fin_cases j <;> simp [q0, RationalInput.model]
      · exact ⟨(0 : Fin 2), by simp [q0, RationalInput.model]⟩
      · intro i; fin_cases i <;> simp [q0, RationalInput.model]
  obtain ⟨S, a, t, l, -, -, -, hopt⟩ := h q0 hn (le_refl _)
    ⟨(0 : Fin 2), by simp [q0]⟩ (0 : Fin 2) (by simp [q0])
  exact no_pruned q0.model (by simp [q0, RationalInput.model])
    (by simp [q0, RationalInput.model]) rfl _ (by simp [q0]) _ l S _ hopt.1
