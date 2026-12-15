-- Prove2me | solution 1 for OAI.NumberTheory.GRH.generalized_riemann_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:04:55.460366+00:00
-- url     : https://prove2.me/submissions/80d7f6c5-b396-4151-b598-7503e91a45f0

import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Definitions.hex_65.hex_e3.Def_ExtendedRiemannHypothesis
import Theorems.hex_df.hex_d6.Thm_AlpoGeChallenge_LFunction_eq_zero_re_of_isPrimitive
import Theorems.hex_12.hex_ce.Thm_GRH_dirichlet_zero_free_bound
import Theorems.hex_41.hex_e2.Thm_GlobalTheory_completedLFunction_ne_zero_of_re_nonpos

/- ASSEMBLY CANDIDATE ONLY: the mathematical reduction modules were checked
locally; the live imported platform dependency modules were not recompiled here. -/

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction MeasureTheory

namespace OaiBridgeCheck

/-- The parity-retaining normal form visible inside the accepted proof of
`GlobalTheory.LFunction_zero_of_re_nonpos`.  The completed-L nonvanishing
input is explicit so this file uses no platform theorem placeholders. -/
theorem zero_of_re_nonpos_normal_form
    (Hcompleted : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ {s : ℂ}, s.re ≤ 0 → (s ≠ 0 ∨ χ ≠ 1) →
        completedLFunction χ s ≠ 0)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (s : ℂ) (hs : s.re ≤ 0) (hL : LFunction χ s = 0) :
    ∃ a n : ℕ, ((a = 0 ∧ χ.Even) ∨ (a = 1 ∧ χ.Odd)) ∧
      s = -((2 * n + a : ℕ) : ℂ) := by
  have h0 : s ≠ 0 ∨ χ ≠ 1 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    have hq : q = 1 := by
      rw [IsPrimitive, conductor_one] at hχ
      exact hχ.symm
    subst hq
    rw [LFunction_modOne_eq, riemannZeta_zero] at hL
    norm_num at hL
  have h0' : s ≠ 0 ∨ q ≠ 1 :=
    h0.imp id (fun h hq => h (level_one' χ hq))
  have hC : completedLFunction χ s ≠ 0 := Hcompleted hχ hs h0
  obtain ⟨a, ha, hpar⟩ : ∃ a : ℕ,
      (∀ w, gammaFactor χ w = Gammaℝ (w + a)) ∧
      ((a = 0 ∧ χ.Even) ∨ (a = 1 ∧ χ.Odd)) := by
    rcases χ.even_or_odd with h | h
    · exact ⟨0, fun w => by simp [h.gammaFactor_def], Or.inl ⟨rfl, h⟩⟩
    · exact ⟨1, fun w => by simp [h.gammaFactor_def], Or.inr ⟨rfl, h⟩⟩
  have hev : LFunction χ =ᶠ[nhds s]
      fun w => completedLFunction χ w * (Gammaℝ (w + a))⁻¹ := by
    have : ∀ᶠ w in nhds s, w ≠ 0 ∨ q ≠ 1 := by
      rcases h0' with h | h
      · exact (eventually_ne_nhds h).mono fun w hw => Or.inl hw
      · exact Filter.Eventually.of_forall fun _ => Or.inr h
    exact this.mono fun w hw => by
      rw [LFunction_eq_completed_div_gammaFactor χ w hw, div_eq_mul_inv, ha]
  have hG : Gammaℝ (s + a) = 0 := by
    have := hev.self_of_nhds
    rw [hL] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hC
    · exact inv_eq_zero.mp h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hG
  refine ⟨a, n, hpar, ?_⟩
  push_cast
  linear_combination hn

#print axioms zero_of_re_nonpos_normal_form

end OaiBridgeCheck
set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open scoped Classical

namespace OaiBridgeCheck
open OAI.NumberTheory.GRH

/-- Exact OAI target, reduced to the three already-live analytic inputs. -/
theorem oaiNontrivialZeroReduction
    (Hcritical : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        LFunction χ s = 0 → s.re = 1 / 2)
    (Hright : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
      (1 / 2 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → LFunction χ s ≠ 0)
    (Hcompleted : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ {s : ℂ}, s.re ≤ 0 → (s ≠ 0 ∨ χ ≠ 1) →
        completedLFunction χ s ≠ 0)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' trivialZeros χ) :
    s.re = 1 / 2 := by
  have hpole : ¬ (χ = 1 ∧ s = 1) := by
    rintro ⟨rfl, rfl⟩
    have hq : q = 1 := by
      rw [IsPrimitive, conductor_one] at hχ
      exact hχ.symm
    subst q
    rw [LFunction_modOne_eq] at hs
    exact riemannZeta_one_ne_zero hs
  rcases lt_trichotomy s.re (1 / 2 : ℝ) with hleft | heq | hright
  · by_cases hpos : 0 < s.re
    · exact Hcritical q χ hχ s hpos (by linarith) hs
    · have hs0 : s.re ≤ 0 := le_of_not_gt hpos
      obtain ⟨a, n, hpar, hs_eq⟩ :=
        zero_of_re_nonpos_normal_form Hcompleted q χ hχ s hs0 hs
      exfalso
      apply hs_nontrivial
      by_cases hq : q = 1
      · subst q
        have hχ1 : χ = 1 := Subsingleton.elim _ _
        have heven : χ.Even := by
          rw [hχ1]
          change (1 : DirichletCharacter ℂ 1) (-1) = 1
          exact MulChar.one_apply (isUnit_of_subsingleton _)
        rcases hpar with ⟨rfl, _⟩ | ⟨ha, hodd⟩
        · rcases n with _ | n
          · exfalso
            simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_zero, neg_zero] at hs_eq
            subst s
            rw [hχ1, LFunction_modOne_eq, riemannZeta_zero] at hs
            norm_num at hs
          · refine ⟨-2 * ((n : ℤ) + 1), ?_, ?_⟩
            · rw [hχ1]
              simp only [trivialZeros, if_pos rfl, Set.mem_setOf_eq]
              exact ⟨n, by ring⟩
            · rw [hs_eq]
              push_cast
              ring
        · exact (DirichletCharacter.not_even_and_odd χ ⟨heven, hodd⟩).elim
      · rcases hpar with ⟨rfl, heven⟩ | ⟨rfl, hodd⟩
        · refine ⟨-2 * (n : ℤ), ?_, ?_⟩
          · simp only [trivialZeros, if_neg hq, if_neg heven.not_odd,
              Set.mem_setOf_eq]
            exact ⟨n, rfl⟩
          · rw [hs_eq]
            push_cast
            ring
        · refine ⟨-2 * (n : ℤ) - 1, ?_, ?_⟩
          · simp only [trivialZeros, if_neg hq, if_pos hodd, Set.mem_setOf_eq]
            exact ⟨n, rfl⟩
          · rw [hs_eq]
            push_cast
            ring
  · exact heq
  · exact (Hright χ hright hpole hs).elim

#print axioms oaiNontrivialZeroReduction

end OaiBridgeCheck

/-- Exact target type for `e376f509-c7ae-58c8-b9b5-88aa9e03b53d`. -/
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ) :
    s.re = 1 / 2 := by
  exact OaiBridgeCheck.oaiNontrivialZeroReduction
    AlpoGeChallenge.LFunction_eq_zero_re_of_isPrimitive
    GRH.dirichlet_zero_free_bound
    GlobalTheory.completedLFunction_ne_zero_of_re_nonpos
    q χ hχ s hs hs_nontrivial
