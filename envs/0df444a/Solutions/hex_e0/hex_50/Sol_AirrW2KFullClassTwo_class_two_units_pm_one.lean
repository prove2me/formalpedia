-- Prove2me | solution 1 for AirrW2KFullClassTwo.class_two_units_pm_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:27.646486+00:00
-- url     : https://prove2.me/submissions/6043e7cc-55dc-418b-b8d2-4bd5803508ca

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_99.hex_44.Def_AirrW2KFullClassTwo

open AirrW2KFullClassTwo

theorem solution {c1 c0 : Int} (hp : IsClassTwoParams c1 c0) (u : QuadInt c1 c0) :
    qNorm u = 1 ↔ u = qOne ∨ u = qNeg qOne := by
  constructor
  · intro hn
    unfold qNorm at hn
    have hb0 : u.b = 0 := by
      by_contra hne
      have hbb : 1 ≤ u.b * u.b := int_sq_ge_one hne
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · nlinarith [mul_self_nonneg (2 * u.a + u.b)]
      · nlinarith [mul_self_nonneg u.a]
      · nlinarith [mul_self_nonneg u.a]
      · nlinarith [mul_self_nonneg u.a]
      · nlinarith [mul_self_nonneg u.a]
    rw [hb0] at hn
    have ha1 : u.a = 1 ∨ u.a = -1 := by
      have haa : u.a * u.a = 1 := by linarith
      have : (u.a - 1) * (u.a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
    rcases u with ⟨a, b⟩
    dsimp only at hb0 ha1
    subst hb0
    rcases ha1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases h with rfl | rfl <;> simp [qNorm, qOne, qNeg]
