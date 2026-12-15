-- Prove2me | solution 1 for P06OrderTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:13:00.291056+00:00
-- url     : https://prove2.me/submissions/f5852aa0-cc65-4e6f-9b62-f248c62b7cce

import Definitions.hex_f6.hex_13.Def_P06OrderResult
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace ElimGadgets
open Finset V
variable {n : ℕ}
private theorem initial (h : 2 ≤ n) : Initial n := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨s,hS,hW⟩
    obtain ⟨i,v,hv,t⟩ := hW (fun _ => some x) (by simp [start])
    cases hv
    have u := hS i {(x,false),(a,true)} (by simp [start,raw])
    have w := hS i {(x,false),(b,true)} (by simp [start,raw])
    have e := hS i {(a,false),(b,false)} (by simp [start,raw])
    simp [t] at u w
    simp [u,w] at e
  · intro i; change ∀ c ∈ raw, c.card=2;decide
  · intro w hw;simp [start] at hw;subst w;simpa
  · intro i v;cases v <;> simp [start,raw]

private def switch (I : Finset (Fin n)) (fromS toS : Side) :=
  fun i => if i ∈ I then toS else fromS
@[simp] private theorem noSwitch (X Y : Side) :
    switch (∅ : Finset (Fin n)) X Y = fun _ => X := by funext i; simp [switch]
@[simp] private theorem allSwitch (X Y : Side) :
    switch (univ : Finset (Fin n)) X Y = fun _ => Y := by funext i; simp [switch]
private theorem addSwitch {I : Finset (Fin n)} (i : Fin n) (X Y : Side) :
    Function.update (switch I X Y) i Y = switch (insert i I) X Y := by
  funext j;by_cases hi : j=i <;> simp [hi,switch,Function.update_apply]
private theorem single (n : ℕ) (v : V) (X Y : Side) (C : Side) (u d : Clause)
    (e : X = insert (insert (v,true) u) (insert (insert (v,false) d) C))
    (z : Y = insert (u ∪ d) C) (ab : absent v (insert u (insert d C))) (vx : x ≠ v) :
    Sweep v univ (n:=n) ⟨fun _ => X,{fun _ => some x}⟩ ⟨fun _ => Y,{fun _ => some x}⟩ n := by
  suffices allI : ∀ I : Finset (Fin n),
      Sweep v I ⟨fun _ => X,{fun _ => some x}⟩ ⟨switch I X Y,{fun _ => some x}⟩ I.card by
    simpa using allI univ
  intro I;induction I using Finset.induction_on with
  | empty => simpa using (Sweep.nil (n:=n) (v:=v) ⟨fun _ => X,{fun _ => some x}⟩)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,←addSwitch]
    apply Sweep.snoc hi ih
    subst Y
    exact Step.pair C u d (by simp [switch,hi,e]) ab (by simp [vx])

private def surviving (I : Finset (Fin n)) : Word n := fun i => if i ∈ I then none else some x
@[simp] private theorem allSurvive :
    surviving (∅ : Finset (Fin n)) = fun _ => some x := by funext i; simp [surviving]
@[simp] private theorem noneSurvive :
    surviving (univ : Finset (Fin n)) = fun _ => none := by funext i; simp [surviving]
private theorem endX (n) : Sweep x univ (n:=n) ⟨fun _ => unitX,{fun _ => some x}⟩
      ⟨fun _ => ∅,{fun _ => none}⟩ n := by
  suffices allI : ∀ I : Finset (Fin n), Sweep x I ⟨fun _ => unitX,{fun _ => some x}⟩
      ⟨switch I unitX ∅,{surviving I}⟩ I.card by simpa using allI univ
  intro I;induction I using Finset.induction_on with
  | empty => simpa using (Sweep.nil (n:=n) (v:=x) ⟨fun _ => unitX,{fun _ => some x}⟩)
  | @insert i I hi ih =>
    have su : Function.update (surviving I) i none = surviving (insert i I) := by
      funext j;by_cases v : j=i <;> simp [surviving,Function.update_apply,v]
    have t := Step.splice (i:=i) (L:=switch I unitX ∅) (P:={surviving I}) ∅ {none}
      (by simp [switch,hi,unitX,tailLit]) (by simp [absent]) (by decide) (by simp [surviving,hi])
    rw [card_insert_of_notMem hi,←addSwitch]
    apply Sweep.snoc hi ih
    simpa [replaceAt,su] using t
private theorem good (n) : Good n := by
  have a1 := single n a raw mid {{(x,false),(b,true)}} {(x,false)} {(b,false)}
    (by decide) (by decide) (by unfold absent;decide) (by decide)
  have a2 := single n b mid unitX ∅ {(x,false)} {(x,false)}
    (by decide) (by decide) (by unfold absent;decide) (by decide)
  exact ⟨_,_,_,_,_,_,a1,a2,endX n,by omega,by simp⟩

private def viable (I : Finset (Fin n)) (P : Pack n) :=
  ∀ w ∈ P, ∀ j, (j ∈ I → w j = some a ∨ w j = some b) ∧ (j ∉ I → w j = some x)
private def both : Finset (Option V) := {some a,some b}

private theorem double {P : Pack n} {i : Fin n} (on : ∀ w ∈ P, w i = some x) :
    (replaceAt i P both).card = P.card*2 := by
  unfold replaceAt
  have inj : Set.InjOn (fun z : Word n × Option V => Function.update z.1 i z.2) ↑(P ×ˢ both) := by
    rintro ⟨v,u⟩ h1 ⟨w,t⟩ h2 he
    have eq := congrFun he i
    simp only [Function.update_self] at eq
    refine Prod.ext ?_ eq
    funext j
    by_cases ji : j=i
    · subst j;exact (on v (mem_product.mp h1).1).trans (on w (mem_product.mp h2).1).symm
    · simpa [Function.update_apply,ji] using congrFun he j
  rw [card_image_of_injOn inj,card_product,show both.card=2 by decide]
private theorem explode (I : Finset (Fin n)) : ∃ P : Pack n,
    Sweep x I (start n) ⟨switch I raw ban,P⟩ (2^(I.card+1)-2) ∧
    P.card=2^I.card ∧ viable I P := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨{fun _ => some x},?_,by simp,?_⟩
    · simpa [start] using (Sweep.nil (v:=x) (start n))
    · simp [viable]
  | @insert i I hi ih =>
    obtain ⟨P,pre,c,v⟩ := ih
    have on := fun w hw => (v w hw i).2 hi
    have s := Step.splice (i:=i) (L:=switch I raw ban) (P:=P) ban both
      (by rw [show switch I raw ban i=raw by simp [switch,hi]];decide) (by unfold absent;decide) (by decide) on
    have d := Sweep.snoc hi pre s
    rw [addSwitch,c,show both.card=2 by decide] at d
    rw [card_insert_of_notMem hi]
    have t : 2^(I.card+1)-2 + 2^I.card*2 = 2^(I.card+1+1)-2 := by
      have p : 0 < 2^I.card := Nat.pow_pos (by decide)
      rw [pow_succ,pow_succ];omega
    rw [t] at d
    refine ⟨_,d,by rw [double on,c,pow_succ],?_⟩
    intro w hw j
    obtain ⟨⟨z,u⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hz,hu⟩ := mem_product.mp h
    by_cases ji : j=i
    · subst j;simpa [Function.update_apply] using (show u=some a ∨ u=some b by simpa [both] using hu)
    · simpa [Function.update_apply,ji] using v z hz j

private theorem bad (n : ℕ) : Bad n := by
  obtain ⟨P,t,cp,v⟩ := explode (univ : Finset (Fin n))
  simp only [card_univ,Fintype.card_fin] at t cp
  have full (w) (h : w ∈ P) (i) := (v w h i).1 (mem_univ i)
  refine ⟨_,t,cp,?_,?_,full,?_⟩
  · simp [cost,switch,cp,ban]
  · simp [switch]
  · intro w hw z _ hs;funext i
    rcases full w hw i with e|e
    · exact e.trans (hs i a e).symm
    · exact e.trans (hs i b e).symm
end ElimGadgets

theorem solution : ∀ n, 2 ≤ n → ElimGadgets.Initial n ∧ ElimGadgets.Good n ∧ ElimGadgets.Bad n := by
  intro n h
  exact ⟨ElimGadgets.initial h,ElimGadgets.good n,ElimGadgets.bad n⟩
