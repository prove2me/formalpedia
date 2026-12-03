-- Prove2me | solution 1 for MPCRO.main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:55:19.576503+00:00
-- url     : https://prove2.me/submissions/c7e62a8e-9d21-42f6-94bc-42d4f58cc7f6

import Theorems.hex_6d.hex_46.Thm_MPCRO_circuits
import Theorems.hex_f6.hex_c9.Thm_MPCRO_preprocessing
import Theorems.hex_dc.hex_96.Thm_MPCRO_honest_majority

open MPCRO

theorem solution : ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ,
    (∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
      1 ≤ t → t + 1 ≤ n → n ≤ 2 ^ ℓ →
      ∃ circ : Circuit K, circ.Computes (selEnc n ℓ K) (select n ℓ K) ∧
        circ.size ≤ 100 * n * ℓ ∧
        ∀ (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
          (P : Protocol n X ℓO (fun _ => SelIn n ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
          P.QueryBound Q → P.SelfDelimiting → P.Correct (select n ℓ K) ε →
          P.CutPrivate (select n ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
          ∃ x : Fin n → SelIn n ℓ K,
            c * n * ℓ * Real.logb 2 (Fintype.card K) * t / ((n : ℝ) - t) ≤ P.expCost x) ∧
    (∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
      1 ≤ t → 2 * t + 2 ≤ n → 1 ≤ ℓ →
      ∃ circ : Circuit K, circ.Computes (hmEnc t ℓ K) (hmSelect n t ℓ K) ∧
        circ.size ≤ 100 * t * ℓ ∧
        ∀ (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
          (P : Protocol n X ℓO (fun _ => HMIn t ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
          P.QueryBound Q → P.SelfDelimiting → P.Correct (hmSelect n t ℓ K) ε →
          P.CutPrivate (hmSelect n t ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
          ∃ x : Fin n → HMIn t ℓ K,
            c * t * ℓ * Real.logb 2 (Fintype.card K) ≤ P.expCost x) := by
  obtain ⟨C₁, h₁⟩ := MPCRO.preprocessing
  obtain ⟨C₂, h₂⟩ := MPCRO.honest_majority
  -- privacy against more queries implies privacy against fewer
  have mono : ∀ {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓO : ℕ} {I O : Fin n → Type}
      (P : Protocol n X ℓO I O) (f : (∀ a, I a) → ∀ a, O a) (t : ℕ) (δ : ℝ) (q q' : ℕ),
      q ≤ q' → P.CutPrivate f t δ q' → P.CutPrivate f t δ q := by
    intro n X _ _ ℓO I O P f t δ q q' hqq h S hS x x' hx hf A hA
    exact h S hS x x' hx hf A fun r τ O => (hA r τ O).trans hqq
  refine ⟨1 / 400, by norm_num, max C₁ C₂, ?_, ?_⟩
  · intro n t ℓ K _ _ _ ht htn hnℓ
    obtain ⟨circ, hsz, hcomp⟩ := (MPCRO.circuits K).1 n ℓ (by omega) hnℓ
    refine ⟨circ, hcomp, hsz, ?_⟩
    intro X _ _ ℓO P Q ε δ hQ hsd hcor hpriv hεδ
    have hp := mono P _ t δ (C₁ * (Q + 1) ^ 2) (max C₁ C₂ * (Q + 1) ^ 2)
      (Nat.mul_le_mul_right _ (le_max_left _ _)) hpriv
    obtain ⟨x, hx⟩ := h₁ n t ℓ K X ℓO P Q ε δ ht htn hQ hsd hcor hp hεδ
    refine ⟨x, le_of_eq_of_le ?_ hx⟩
    have : (0 : ℝ) < (n : ℝ) - t := by
      have : (t : ℝ) + 1 ≤ n := by exact_mod_cast htn
      linarith
    field_simp
  · intro n t ℓ K _ _ _ ht htn hℓ
    obtain ⟨circ, hsz, hcomp⟩ := (MPCRO.circuits K).2 n t ℓ ht (by omega) hℓ
    refine ⟨circ, hcomp, hsz, ?_⟩
    intro X _ _ ℓO P Q ε δ hQ hsd hcor hpriv hεδ
    have hp := mono P _ t δ (C₂ * (Q + 1) ^ 2) (max C₁ C₂ * (Q + 1) ^ 2)
      (Nat.mul_le_mul_right _ (le_max_right _ _)) hpriv
    obtain ⟨x, hx⟩ := h₂ n t ℓ K X ℓO P Q ε δ ht htn hQ hsd hcor hp hεδ
    refine ⟨x, le_trans ?_ hx⟩
    have hq : 0 ≤ Real.logb 2 (Fintype.card K) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
    have : (0 : ℝ) ≤ t * ℓ := by positivity
    nlinarith [mul_nonneg this hq]
