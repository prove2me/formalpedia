-- Prove2me | solution 1 for LawsOfForm.huntington_fourth_set
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:46:49.566691+00:00
-- url     : https://prove2.me/submissions/93e2d7bd-ce88-46d2-b445-5bba4730d1dc

import Mathlib.Logic.Basic

set_option autoImplicit false

namespace HuntingtonFourthSet

variable {α : Type} [Add α] [Std.Commutative (α := α) (· + ·)] [Std.Associative (α := α) (· + ·)]
  [Std.IdempotentOp (α := α) (· + ·)] (N : α → α)

omit [Std.Associative (α := α) (· + ·)] [Std.IdempotentOp (α := α) (· + ·)] in
theorem hcomm (a b : α) : a + b = b + a := Std.Commutative.comm a b
omit [Std.Commutative (α := α) (· + ·)] [Std.IdempotentOp (α := α) (· + ·)] in
theorem hassoc (a b c : α) : a + b + c = a + (b + c) := Std.Associative.assoc a b c
omit [Std.Commutative (α := α) (· + ·)] [Std.Associative (α := α) (· + ·)] in
theorem hidem (a : α) : a + a = a := Std.IdempotentOp.idempotent a

variable (h6 : ∀ a b : α, N (N a + N b) + N (N a + b) = a)
include h6

theorem t49 (a : α) : a + N a = N a + N (N a) := by
  have e := congrArg₂ (· + ·) (h6 a (N (N a))) (h6 (N a) (N (N a)))
  have f := congrArg₂ (· + ·) (h6 (N a) (N a)) (h6 (N (N a)) (N a))
  exact e.symm.trans (Eq.trans (by ac_rfl) f)

theorem t410 (a : α) : N (N a) = a := by
  have e := h6 a (N (N a))
  have f := h6 (N (N a)) (N a)
  rw [t49 N h6 (N a)] at e
  exact f.symm.trans (Eq.trans (by ac_rfl) e)

theorem t411 (a b : α) : a + N a = b + N b := by
  have e1 := h6 a (N b)
  have e2 := h6 (N a) (N b)
  have f1 := h6 b (N a)
  have f2 := h6 (N b) (N a)
  simp only [t410 N h6] at e1 e2 f1 f2
  exact (congrArg₂ (· + ·) e1 e2).symm.trans (Eq.trans (by ac_rfl) (congrArg₂ (· + ·) f1 f2))

theorem t415 (a b : α) : N (b + N b) + a = a := by
  have e := h6 a a
  rw [hidem, t410 N h6, hcomm (N a) a, t411 N h6 a b] at e
  rw [hcomm]; exact e

theorem t422 (a b : α) : a + (b + N b) = b + N b := by
  rw [t411 N h6 b a, ← hassoc, hidem]

theorem split2 (s t : α) : N (s + N t) + N (s + t) = N s := by
  have e := h6 (N s) t
  rw [t410 N h6] at e; exact e

theorem t426 (a b c : α) (h1 : N a + b = c + N c) (h2 : N b + a = c + N c) : a = b := by
  have e := h6 a b
  have f := h6 b a
  rw [h1, hcomm, t415 N h6] at e
  rw [h2, hcomm, t415 N h6] at f
  rw [hcomm (N b) (N a)] at f
  exact e.symm.trans f

theorem t427 (a b c : α) (h1 : a + b = c + N c) (h2 : N (N a + N b) = N (c + N c)) : N a = b := by
  apply t426 N h6 (N a) b c
  · rw [t410 N h6]; exact h1
  · have := congrArg N h2
    rw [t410 N h6, t410 N h6] at this
    rw [hcomm]; exact this

theorem t432 (a b c : α) :
    N (N a + N b) + N (N a + N c) + (N a + N (b + c)) = a + N a := by
  have big : N (N a + N b + N c) + N (N a + N b + c) + (N (N a + N c + N b) + N (N a + N c + b)) +
      ((N (a + N b + N c) + N (a + N b + c) + (N (a + b + N c) + N (a + b + c))) +
        (N (b + c + N a) + N (b + c + a))) =
      N (N a + N b) + N (N a + N c) + (N a + N (b + c)) := by
    rw [split2 N h6 (N a + N b) c, split2 N h6 (N a + N c) b, split2 N h6 (a + N b) c,
      split2 N h6 (a + b) c, split2 N h6 a b, split2 N h6 (b + c) a]
  rw [← big]
  have e : N (N a + N b + N c) + N (N a + N b + c) + (N (N a + N c + N b) + N (N a + N c + b)) +
      ((N (a + N b + N c) + N (a + N b + c) + (N (a + b + N c) + N (a + b + c))) +
        (N (b + c + N a) + N (b + c + a))) =
      N (N a + N b + N c) + N (N a + N b + c) + (N (N a + b + N c) + N (N a + b + c)) +
      (N (a + N b + N c) + N (a + N b + c) + (N (a + b + N c) + N (a + b + c))) := by ac_rfl
  rw [e, split2 N h6 (N a + N b) c, split2 N h6 (N a + b) c, split2 N h6 (a + N b) c,
    split2 N h6 (a + b) c, split2 N h6 (N a) b, split2 N h6 a b, t410 N h6]

theorem tz (a y w c : α) (h1 : N (N a + N y) = N (c + N c)) (h2 : N (N a + N w) = N (c + N c)) :
    N (N a + N (y + w)) = N (c + N c) := by
  have e := t432 N h6 a y w
  rw [h1, h2, hidem, t415 N h6] at e
  rw [e, t411 N h6 a c]

theorem t434 (a b c : α) :
    N (N a + N (b + c)) = N (N a + N b) + N (N a + N c) := by
  have hab : N (N (N (N a + N b)) + N (N a + N (b + c))) = N (a + N a) := by
    apply tz N h6
    · rw [t410 N h6, t410 N h6, show N a + N b + a = N b + (a + N a) by ac_rfl, t422 N h6]
    · rw [t410 N h6, t410 N h6, show N a + N b + (b + c) = (N a + c) + (b + N b) by ac_rfl,
        t422 N h6, t411 N h6 b a]
  have hac : N (N (N (N a + N c)) + N (N a + N (b + c))) = N (a + N a) := by
    apply tz N h6
    · rw [t410 N h6, t410 N h6, show N a + N c + a = N c + (a + N a) by ac_rfl, t422 N h6]
    · rw [t410 N h6, t410 N h6, show N a + N c + (b + c) = (N a + b) + (c + N c) by ac_rfl,
        t422 N h6, t411 N h6 c a]
  have hx : N (N (N a + N (b + c)) + N (N (N a + N b) + N (N a + N c))) = N (a + N a) := by
    apply tz N h6
    · rw [hcomm]; exact hab
    · rw [hcomm]; exact hac
  have := t427 N h6 (N (N a + N b) + N (N a + N c)) (N a + N (b + c)) a (t432 N h6 a b c)
    (by rw [hcomm]; exact hx)
  rw [← this, t410 N h6]

theorem t435 (a b c : α) : a + N (N b + N c) = N (N (a + b) + N (a + c)) := by
  have e := t434 N h6 (N a) (N b) (N c)
  simp only [t410 N h6] at e
  have := congrArg N e
  rw [t410 N h6] at this
  exact this

end HuntingtonFourthSet

open HuntingtonFourthSet in
theorem solution {α : Type} (add : α → α → α) (neg : α → α)
    (h3 : ∀ a b : α, add a b = add b a) (h4 : ∀ a b c : α, add (add a b) c = add a (add b c))
    (h5 : ∀ a : α, add a a = a)
    (h6 : ∀ a b : α, add (neg (add (neg a) (neg b))) (neg (add (neg a) b)) = a) :
    (∀ a : α, neg (neg a) = a) ∧
    (∀ a b : α, add a (neg a) = add b (neg b)) ∧
    (∀ a b : α, add (neg (add b (neg b))) a = a) ∧
    (∀ a b c : α, neg (add (neg a) (neg (add b c))) =
      add (neg (add (neg a) (neg b))) (neg (add (neg a) (neg c)))) ∧
    (∀ a b c : α, add a (neg (add (neg b) (neg c))) = neg (add (neg (add a b)) (neg (add a c)))) := by
  let _ : Add α := ⟨add⟩
  have _ : Std.Commutative (α := α) (· + ·) := ⟨h3⟩
  have _ : Std.Associative (α := α) (· + ·) := ⟨h4⟩
  have _ : Std.IdempotentOp (α := α) (· + ·) := ⟨h5⟩
  exact ⟨t410 neg h6, t411 neg h6, t415 neg h6, t434 neg h6, t435 neg h6⟩

#print axioms solution
