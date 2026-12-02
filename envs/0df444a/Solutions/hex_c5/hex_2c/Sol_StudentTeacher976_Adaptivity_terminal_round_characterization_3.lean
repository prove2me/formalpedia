-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.terminal_round_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:33:29.567438+00:00
-- url     : https://prove2.me/submissions/c39e486a-7d5b-4e61-9505-163c2598b89f

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_79.hex_57.Thm_StudentTeacher976_Adaptivity_winning_iff_all_honest_causal_teachers_solve
import Theorems.hex_df.hex_52.Thm_StudentTeacher976_Adaptivity_parallel_batch_validity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalCharacterization

abbrev Teacher := Word → ℕ → List (List Word) → List Word

def run (teacher : Teacher) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := run teacher x t; H ++ [teacher x t H]

theorem run_length (teacher : Teacher) (x : Word) (t : ℕ) :
    (run teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,List.length_append,List.length_cons,List.length_nil,ih]

theorem run_take (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s≤t) :
    (run teacher x t).take s=run teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [run_length])
    · rw [run,List.take_append_of_le_length (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_get (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s<t) :
    (run teacher x t).getD s []=teacher x s (run teacher x s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [run,List.getD_append_right _ _ _ _ (by rw [run_length])]
      simp only [run_length,Nat.sub_self,List.getD_cons_zero]
    · rw [run,List.getD_append _ _ _ _ (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_eq_rec (teacher : Teacher) (x : Word) :
    run teacher x=Nat.rec [] (fun t past => past ++ [teacher x t past]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [run,ih]

theorem run_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (q : ℕ→ℕ) (teacher : Teacher)
    (hlegal : ∀ x t H,(teacher x t H).length=resource q x.length ∧
      ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length)
    (x : Word) (t : ℕ) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (run teacher x t) := by
  induction t with
  | zero => exact ⟨rfl,by simp [run]⟩
  | succ t ih =>
    refine ⟨run_length teacher x _,?_⟩
    intro B hB
    rcases List.mem_append.mp hB with hp | hn
    · exact ih.2 B hp
    · have he : B=teacher x t (run teacher x t) := by simpa only [List.mem_singleton] using hn
      rw [he]
      exact hlegal x t _

end StudentTeacher976.Adaptivity.CausalUniversalCharacterization
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TerminalViaCausalTeachers
open CausalUniversalCharacterization

theorem characterization {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) (r q : ℕ→ℕ) (hrpos : ∀ n,0<resource r n) :
    StudentWins P r q f ↔
      ∀ (x : Word) (H : List (List Word)),
        HistoryShape H.length (resource q x.length) (P.refutationLength.eval x.length) H →
        H.length+1=resource r x.length →
        (∀ t<H.length,∀ j<resource q x.length,
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) →
        ∃ j,j<resource q x.length ∧ R x ((f x H.length H).getD j []) := by
  classical
  constructor
  · intro hwin x H hH hlen hbad
    apply (parallel_batch_validity P x (fun j => (f x H.length H).getD j [])
      (resource q x.length)).mp
    intro B hBlen hBwidth
    have hfull : HistoryShape (resource r x.length) (resource q x.length)
        (P.refutationLength.eval x.length) (H++[B]) := by
      refine ⟨by simp only [List.length_append,List.length_cons,List.length_nil];omega,?_⟩
      intro C hC
      rcases List.mem_append.mp hC with hc | hc
      · exact hH.2 C hc
      · have he : C=B := by simpa only [List.mem_singleton] using hc
        subst C
        exact ⟨hBlen,hBwidth⟩
    obtain ⟨t,ht,j,hj,hp⟩ := hwin x (H++[B]) hfull
    by_cases hearly : t<H.length
    · have htake : (H++[B]).take t=H.take t := List.take_append_of_le_length hearly.le
      have hget : (H++[B]).getD t []=H.getD t [] :=
        List.getD_append _ _ _ _ hearly
      rw [htake,hget] at hp
      exact False.elim (hbad t hearly j hj hp)
    · have he : t=H.length := by omega
      subst t
      have htake : (H++[B]).take H.length=H := by simp
      have hget : (H++[B]).getD H.length []=B := by
        rw [List.getD_append_right _ _ _ _ le_rfl]
        simp
      rw [htake,hget] at hp
      exact ⟨j,hj,hp⟩
  · intro hterminal
    apply (winning_iff_all_honest_causal_teachers_solve P r q f).mpr
    intro teacher hlegal hhonest x
    simp only [←run_eq_rec]
    let a := resource r x.length-1
    have hlast : a+1=resource r x.length := by
      have hp := hrpos x.length
      dsimp only [a]
      omega
    by_cases hearly : ∃ t,t<a ∧ ∃ j,j<resource q x.length ∧
        R x ((f x t (run teacher x t)).getD j [])
    · obtain ⟨t,ht,j,hj,hR⟩ := hearly
      exact ⟨t,by omega,j,hj,hR⟩
    · let H := run teacher x a
      have hlen : H.length=a := run_length teacher x a
      have hH : HistoryShape H.length (resource q x.length)
          (P.refutationLength.eval x.length) H := by
        rw [hlen]
        exact run_shape P q teacher hlegal x a
      have hbad : ∀ t,t<H.length → ∀ j,j<resource q x.length →
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by
        intro t ht j hj hp
        have hta : t<a := by omega
        change P.test x ((f x t ((run teacher x a).take t)).getD j [])
          (((run teacher x a).getD t []).getD j []) at hp
        rw [run_take teacher x t a hta.le,run_get teacher x t a hta] at hp
        exact hearly ⟨t,hta,j,hj,hhonest x t _ j hj hp⟩
      obtain ⟨j,hj,hR⟩ := hterminal x H hH (by omega) hbad
      exact ⟨a,by omega,j,hj,by simpa only [hlen,H] using hR⟩
end StudentTeacher976.Adaptivity.TerminalViaCausalTeachers
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) (r q : ℕ → ℕ) (hrpos : ∀ n,0<resource r n) :
    StudentWins P r q f ↔
      ∀ (x : Word) (H : List (List Word)),
        HistoryShape H.length (resource q x.length) (P.refutationLength.eval x.length) H →
        H.length+1=resource r x.length →
        (∀ t<H.length,∀ j<resource q x.length,
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) →
        ∃ j,j<resource q x.length ∧ R x ((f x H.length H).getD j []) := TerminalViaCausalTeachers.characterization P f r q hrpos
end
