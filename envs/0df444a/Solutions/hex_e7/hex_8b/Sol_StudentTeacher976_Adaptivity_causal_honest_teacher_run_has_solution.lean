-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.causal_honest_teacher_run_has_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:48:37.381335+00:00
-- url     : https://prove2.me/submissions/2785c9a2-530c-42d2-a1a6-46ba7ed94f80

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalHonestTeacherRun
open QAdvFew.PoQOracle
def history (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := history f teacher x t
    H ++ [teacher x t H (f x t H)]

theorem history_length (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (t : ℕ) :
    (history f teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history,ih]

theorem history_take (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s≤t) :
    (history f teacher x t).take s=history f teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [history_length])
    · rw [history,List.take_append_of_le_length (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_getD (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s<t) :
    (history f teacher x t).getD s []=teacher x s (history f teacher x s) (f x s (history f teacher x s)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [history,List.getD_append_right _ _ _ _ (by rw [history_length])]
      simp [history_length]
    · rw [history,List.getD_append _ _ _ _ (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f) (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hwidth : ∀ x t past C, (teacher x t past C).length=C.length ∧
      ∀ z∈teacher x t past C,z.length=P.refutationLength.eval x.length)
    (x : Word) (t : ℕ) (ht : t≤resource r x.length) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (history f teacher x t) := by
  refine ⟨history_length _ _ _ _,?_⟩
  induction t with
  | zero => simp [history]
  | succ t ih =>
    have hprev : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length)
        (history f teacher x t) := ⟨history_length _ _ _ _,ih (by omega)⟩
    have hlen := (hshape.1.choose_spec x t _ (by omega) hprev).1
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact (ih (by omega)) B hB
    · have he : B=teacher x t (history f teacher x t) (f x t (history f teacher x t)) := by simpa using hB
      subst B
      exact ⟨(hwidth x t (history f teacher x t) _).1.trans hlen,(hwidth x t (history f teacher x t) _).2⟩

theorem history_eq_rec (f : Student)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    history f teacher x = Nat.rec [] (fun t past => past ++ [teacher x t past (f x t past)]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [history,ih]

theorem solution_exists {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hwidth : ∀ x t past C,(teacher x t past C).length=C.length ∧
      ∀ z∈teacher x t past C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x t past C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x t past C).getD j [])) →
      ∃ y∈C,R x y) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    ∃ t,t<resource r x.length ∧ ∃ y∈f x t (H t),R x y := by
  dsimp only
  have hrec (t : ℕ) : history f teacher x t = Nat.rec []
      (fun u past => past ++ [teacher x u past (f x u past)]) t :=
    congrFun (history_eq_rec f teacher x) t
  simp_rw [← hrec]
  obtain ⟨t,ht,j,hj,h⟩ := hwin x (history f teacher x (resource r x.length))
    (history_shape P r q f hshape teacher hwidth x _ le_rfl)
  rw [history_take _ _ _ _ _ ht.le,history_getD _ _ _ _ _ ht] at h
  have hlen := (hshape.1.choose_spec x t _ ht
    (history_shape P r q f hshape teacher hwidth x _ ht.le)).1
  obtain ⟨y,hy,hRy⟩ := hsound x t (history f teacher x t) (f x t (history f teacher x t)) ⟨j,by omega,h⟩
  exact ⟨t,ht,y,hy,hRy⟩
end StudentTeacher976.Adaptivity.CausalHonestTeacherRun
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hwidth : ∀ x t past C,(teacher x t past C).length=C.length ∧
      ∀ z∈teacher x t past C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x t past C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x t past C).getD j [])) →
      ∃ y∈C,R x y) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    ∃ t,t<resource r x.length ∧ ∃ y∈f x t (H t),R x y := CausalHonestTeacherRun.solution_exists P r q f hshape hwin teacher hwidth hsound x
end
