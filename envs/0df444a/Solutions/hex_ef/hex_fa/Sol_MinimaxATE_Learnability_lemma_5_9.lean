-- Prove2me | solution 1 for MinimaxATE.Learnability.lemma_5_9
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:04.626463+00:00
-- url     : https://prove2.me/submissions/7f34f0ec-3a42-401c-859e-bdf02f16e3a0

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators

set_option autoImplicit false

theorem solution : ¬ (∃ CA : ℝ, 0 < CA ∧
    ∀ (N q : ℕ), 1 ≤ N → 1 ≤ q →
    ∀ (F : Finset (Fin N → ℤ)), (∀ f ∈ F, ∀ j, -(q : ℤ) ≤ f j ∧ f j ≤ q) →
      (∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ ≠ f₂ → ∃ j, Int.sign (f₁ j) ≠ Int.sign (f₂ j)) →
    ∀ (k : ℕ), ∑ i ∈ Finset.range k, N.choose i < F.card →
      ∃ (I : Finset (Fin N)) (um up : Fin N → ℤ),
        (∀ i ∈ I, -(q : ℤ) ≤ um i ∧ um i ≤ -1 ∧ 1 ≤ up i ∧ up i ≤ q) ∧
        (∀ g : Fin N → Bool, ∃ f ∈ F, ∀ i ∈ I, f i = if g i then up i else um i) ∧
        (k : ℝ) / (CA * Real.logb 2 q ^ 2) ≤ I.card) := by
  classical
  rintro ⟨CA, hCA, h⟩
  let f0 : Fin 1 → ℤ := fun _ => 0
  let f1 : Fin 1 → ℤ := fun _ => 1
  let F : Finset (Fin 1 → ℤ) := {f0, f1}
  have hne : f0 ≠ f1 := by
    intro heq
    have hc := congrFun heq (0 : Fin 1)
    norm_num [f0, f1] at hc
  have hbounds : ∀ f ∈ F, ∀ j, -(2 : ℤ) ≤ f j ∧ f j ≤ 2 := by
    intro f hf j
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> norm_num [f0, f1]
  have hseparated : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
      ∃ j, Int.sign (f j) ≠ Int.sign (g j) := by
    intro f hf g hg hfg
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf hg
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
    · exact (hfg rfl).elim
    · exact ⟨0, by norm_num [f0, f1]⟩
    · exact ⟨0, by norm_num [f0, f1]⟩
    · exact (hfg rfl).elim
  have hsize : (∑ i ∈ Finset.range 1, (1 : ℕ).choose i) < F.card := by
    simp [F, hne]
  rcases h 1 2 (by decide) (by decide) F hbounds hseparated 1 hsize with
    ⟨I, um, up, hvalues, hshatter, hcard⟩
  have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlogb : Real.logb 2 (2 : ℝ) = 1 := by simp [Real.logb, hlog]
  norm_num [hlogb] at hcard
  have hcardpos : (0 : ℝ) < (I.card : ℝ) :=
    lt_of_lt_of_le (inv_pos.mpr hCA) hcard
  have hc : I.card ≠ 0 := by
    intro hc
    simp [hc] at hcardpos
  have hI : I.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  rcases hI with ⟨i, hi⟩
  rcases hshatter (fun _ => false) with ⟨f, hf, hfi⟩
  have hum : um i ≤ -1 := (hvalues i hi).2.1
  have hfeq : f i = um i := by simpa using hfi i hi
  have hfnonneg : 0 ≤ f i := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> norm_num [f0, f1]
  have hc : (0 : ℤ) ≤ -1 := le_trans (hfeq ▸ hfnonneg) hum
  norm_num at hc
