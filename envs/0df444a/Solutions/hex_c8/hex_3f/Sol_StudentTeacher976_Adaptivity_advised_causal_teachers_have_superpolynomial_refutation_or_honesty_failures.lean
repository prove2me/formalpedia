-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_refutation_or_honesty_failures
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:25:14.806587+00:00
-- url     : https://prove2.me/submissions/91c84aae-f426-4f94-a7dc-049db1f250be

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_8a.hex_f1.Thm_StudentTeacher976_Adaptivity_advised_selector_with_legality_only_on_refuted_rounds
import Theorems.hex_d6.hex_1d.Thm_StudentTeacher976_Adaptivity_advised_selector_nonexistence_iff_superpolynomial_failures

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

theorem history_eq_rec (f : Student)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    history f teacher x = Nat.rec [] (fun t past => past ++ [teacher x t past (f x t past)]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [history,ih]


end StudentTeacher976.Adaptivity.CausalHonestTeacherRun
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RefutationHonestyObstruction
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
open CausalHonestTeacherRun (history history_eq_rec history_length)
private theorem shape_until {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word)
    (N : ℕ) (hN : N≤resource r x.length)
    (hw : ∀ t,t<N →
      (teacher x t (history f teacher x t) (f x t (history f teacher x t))).length=
        (f x t (history f teacher x t)).length ∧
      ∀ z∈teacher x t (history f teacher x t) (f x t (history f teacher x t)),
        z.length=P.refutationLength.eval x.length)
    (t : ℕ) (ht : t≤N) :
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
      exact ⟨(hw t (by omega)).1.trans hlen,(hw t (by omega)).2⟩

theorem obstruction (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ Good x) ∧ p.eval n<V.card := by
  classical
  let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
    (fun t past => past ++ [teacher x t past (f x t past)])
  let D : Set Word := {x |
      (∀ t,t<resource r x.length →
        (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))}
  change ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
    0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ x∉D) ∧ p.eval n<V.card
  have hrec (x : Word) (t : ℕ) : history f teacher x t=H x t :=
    congrFun (history_eq_rec f teacher x) t
  have hqueries (x : Word) (hx : x∈D) (t : ℕ) (ht : t<resource r x.length)
      (hn : ∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) :
      (f x t (H x t)).length=resource q x.length := by
    have hw : ∀ u,u<t →
        (teacher x u (history f teacher x u) (f x u (history f teacher x u))).length=
          (f x u (history f teacher x u)).length ∧
        ∀ z∈teacher x u (history f teacher x u) (f x u (history f teacher x u)),
          z.length=P.refutationLength.eval x.length := by
      intro u hu
      have hnu : ∀ s,s≤u → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j []) :=
        fun s hs j hj => hn s (by omega) j hj
      simpa only [hrec] using hx.1 u (by omega) hnu
    have hlegal := shape_until P r q f hshape teacher x t ht.le hw t le_rfl
    simpa only [hrec] using (hshape.1.choose_spec x t _ ht hlegal).1
  obtain ⟨S,hS,hSs⟩ := advised_selector_with_legality_only_on_refuted_rounds i P r q hr hq f hf
    teacher D hTeacher hqueries (by
      intro x hx t ht hn
      exact ⟨(hx.1 t ht hn).1.trans
        (hqueries x hx t ht (fun s hs j hj => hn s hs.le j hj)),(hx.1 t ht hn).2⟩)
    (fun x _ K hK => hwin x K hK) (by
      intro x hx t ht hn j hj
      have hj' : j<(f x t (H x t)).length := by rw [hqueries x hx t ht hn];exact hj
      exact hx.2 t ht hn j hj')
  have htotal (x : Word) : ∃ y,R x y ∧ y.length≤P.answerBound.eval x.length := by
    obtain ⟨y,hy⟩ := P.total x
    exact ⟨y,hy,P.bounded x y hy⟩
  intro p N
  obtain ⟨n,V,hn,hN,hV,hcard⟩ := (advised_selector_nonexistence_iff_superpolynomial_failures
    i R P.answerBound htotal).mp hhard S hS p N
  refine ⟨n,V,hn,hN,?_,hcard⟩
  intro x hx
  exact ⟨(hV x hx).1,fun hD => (hV x hx).2 (hSs x hD)⟩
end StudentTeacher976.Adaptivity.RefutationHonestyObstruction
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ Good x) ∧ p.eval n<V.card := RefutationHonestyObstruction.obstruction i P hhard r q hr hq f hf hshape hwin teacher hTeacher
end
