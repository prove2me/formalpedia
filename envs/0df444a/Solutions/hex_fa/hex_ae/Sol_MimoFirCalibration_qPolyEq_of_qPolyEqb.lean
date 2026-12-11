-- Prove2me | solution 1 for MimoFirCalibration.qPolyEq_of_qPolyEqb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:59:00.734376+00:00
-- url     : https://prove2.me/submissions/0167df43-9ed7-44b9-8e64-ce11c4f08b12

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem aux_lemma {p q : QPoly} : ∀ (n : Nat),
    qPolyEqbAux p q n = true → ∀ k < n, qEq (qPolyCoeffAt p k) (qPolyCoeffAt q k) := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    simp only [qPolyEqbAux, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact ih h.2 k hk
    · subst hk
      have := h.1
      simpa [qEqb, qEq] using this

theorem zero_lemma : ∀ (p : QPoly) (k : Nat), p.length ≤ k →
    qPolyCoeffAt p k = qZero := by
  intro p
  induction p with
  | nil => intro k _; cases k <;> rfl
  | cons c cs ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ n => exact ih n (by simpa using hk)

theorem solution {p q : QPoly} (h : qPolyEqb p q = true) : qPolyEq p q := by
  intro k
  by_cases hk : k < Nat.max p.length q.length
  · exact aux_lemma _ h k hk
  · have h1 : p.length ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.not_lt.mp hk)
    have h2 : q.length ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.not_lt.mp hk)
    rw [zero_lemma p k h1, zero_lemma q k h2]
    simp [qEq]
