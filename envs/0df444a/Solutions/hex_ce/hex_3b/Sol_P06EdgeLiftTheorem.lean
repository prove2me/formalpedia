-- Prove2me | solution 1 for P06EdgeLiftTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:09:01.573147+00:00
-- url     : https://prove2.me/submissions/c4fcf093-ab1d-4604-a974-d2ed7113e8f8

import Definitions.hex_43.hex_cc.Def_P06EdgeLift
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
namespace P06EdgeLift.Biclique
open Multiset
variable {G : Graph} {d n m : ℕ} {s t r c a b : Term} {i j k l : ℕ}

@[simp] private theorem val_cons {R : Type} [CommRing R] (v : Env R) (e : Edge) (s : Term) :
    value v (e ::ₘ s) = v.u e * value v s := by simp [value]

@[simp] private theorem key_cons (i j : ℕ) (s : Term) :
    key ((i,j) ::ₘ s) = insert (Sum.inl i) (insert (Sum.inr j) (key s)) := by
  ext z; cases z <;> simp [key]

@[simp] private theorem key_add (a b : Term) : key (a+b) = key a ∪ key b := by
  ext z; cases z <;> simp [key]

@[simp] private theorem fits_cons : Fits G ((i,j) ::ₘ s) ↔ G i j ∧ Fits G s := by
  simp [Fits]

@[simp] private theorem fits_add : Fits G (a+b) ↔ Fits G a ∧ Fits G b := by
  simp [Fits];grind

private theorem findL (h : Sum.inl i ∈ key a) : ∃ j s, a=(i,j) ::ₘ s := by
  simp [key] at h
  obtain ⟨j,hj⟩ := h
  exact ⟨j,Multiset.exists_cons_of_mem hj⟩

private theorem findR (h : Sum.inr j ∈ key a) : ∃ i s, a=(i,j) ::ₘ s := by
  simp [key] at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,Multiset.exists_cons_of_mem hi⟩

private def Link (G : Graph) (d n : ℕ) (s t : Term) : Prop :=
  ∃ w : List ProofTerm, Allowed G (d+1) w ∧ w.length ≤ n ∧
    ∀ (R : Type) [CommRing R] [CharP R 2] (v : Env R), run v.strong w = value v s + value v t

private theorem reflL (h : s=t) : Link G d n s t := by
  subst t;exact ⟨[],by simp [Allowed],by simp,fun R _ _ v => by simp [run,CharTwo.add_self_eq_zero]⟩

private theorem flipL (h : Link G d n s t) : Link G d n t s := by
  obtain ⟨w,f,b,g⟩ := h
  exact ⟨w,f,b,fun R _ _ v => by rw [g,add_comm]⟩

private theorem chain {N : ℕ} (h : Link G d n s t) (g : Link G d m t r) (hi : n+m ≤ N) :
    Link G d N s r := by
  obtain ⟨x,fx,bx,gx⟩ := h
  obtain ⟨y,fy,by',gy⟩ := g
  refine ⟨x++y,?_,by simp;omega,?_⟩
  · intro e he;exact (List.mem_append.mp he).elim (fx e) (fy e)
  intro R _ _ v
  have he : run v.strong (x++y)=run v.strong x+run v.strong y := by simp [run]
  rw [he,gx,gy,add_assoc,← add_assoc (value v t),CharTwo.add_self_eq_zero,zero_add]

private theorem three {R : Type} [CommRing R] [CharP R 2] : (3 : R) = 1 := by
  rw [show (3:R) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]

private theorem value_strong {R : Type} [CommRing R] (v : Env R) (s : Term) :
    value v.strong s = value v s := rfl

private theorem swap_strong {R : Type} [CommRing R] [CharP R 2] (v : Env R) (i j k l : ℕ) :
    swapPoly v.strong (i,j) (k,l) (i,l) (k,j) =
      v.u (i,j)*v.u (k,l) + v.u (i,l)*v.u (k,j) := by
  simp only [swapPoly,Env.strong]
  ring_nf
  simp [CharTwo.two_eq_zero,three]
private theorem rect_swap (hr : Rect G) (ij : G i j) (kl : G k l) (il : G i l)
    (hs : Fits G s) (hd : s.card+2 ≤ d) :
    Link G d 1 ((i,j) ::ₘ (k,l) ::ₘ s) ((i,l) ::ₘ (k,j) ::ₘ s) := by
  refine ⟨[(s,.swap i j k l)],?_,le_rfl,?_⟩
  · simp [Allowed,Move.legal,Move.degree,ij,kl,il,hr k l i j kl ij il,hs];omega
  intro R _ _ v
  simp only [run,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,val_cons,Move.eval,swap_strong,value_strong]
  ring

private theorem bool_strong {R : Type} [CommRing R] [CharP R 2] (v : Env R) (e : Edge) :
    boolPoly v.strong e = v.u e * v.u e + v.u e := by
  simp only [boolPoly,Env.strong]
  ring_nf
  have four : (4 : R) = 0 := by rw [show (4:R)=2+2 by ring,CharTwo.two_eq_zero,zero_add]
  simp [CharTwo.two_eq_zero,four]

private theorem toggle (hr : Rect G) (ij : G i j) (fs : Fits G s)
    (hl : Sum.inl i ∈ key s) (hj : Sum.inr j ∈ key s) (hd : s.card ≤ d) :
    Link G d 1 ((i,j) ::ₘ s) s := by
  obtain ⟨l,a,rfl⟩ := findL hl
  simp only [key_cons,Finset.mem_insert,Sum.inr.injEq,reduceCtorEq,false_or] at hj
  obtain ⟨il,fa⟩ := fits_cons.mp fs
  simp only [card_cons] at hd
  rcases hj with rfl|hj
  · refine ⟨[(a,.dup (i,j))],?_,le_rfl,?_⟩
    · simp [Allowed,fa,Move.legal,Move.degree,ij];omega
    intro R _ _ v
    simp only [run,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,val_cons,Move.eval,bool_strong,value_strong]
    ring
  obtain ⟨k,b,rfl⟩ := findR hj
  obtain ⟨kj,fb⟩ := fits_cons.mp fa
  simp only [card_cons] at hd
  refine ⟨[(b,.path i l k j)],?_,le_rfl,?_⟩
  · simp [Allowed,fb,Move.legal,Move.degree,ij,il,kj,hr k j i l kj il ij];omega
  intro R _ _ v
  simp only [run,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,val_cons,Move.eval,swap_strong,bool_strong,value_strong]
  simp only [Env.strong]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- A fresh first coordinate shared by the two tails can be pinned with
    one toric swap. If both second coordinates are already pinned, two
    redundant-edge toggles suffice, temporarily using one extra edge. -/
private theorem meetL (hr : Rect G) (fc : Fits G c)
    (fa : Fits G ((i,j) ::ₘ a)) (fb : Fits G ((i,l) ::ₘ b))
    (ha : c.card+a.card+1 ≤ d) (hb : c.card+b.card+1 ≤ d)
    (hk : key ((i,j) ::ₘ (c+a))=key ((i,l) ::ₘ (c+b))) :
    ∃ e x y, Fits G (e ::ₘ c) ∧ Fits G x ∧ Fits G y ∧
      x.card=a.card ∧ y.card=b.card ∧ key ((e ::ₘ c)+x)=key ((e ::ₘ c)+y) ∧
      Link G d 2 ((i,j) ::ₘ (c+a)) ((e ::ₘ c)+x) ∧
      Link G d 2 ((i,l) ::ₘ (c+b)) ((e ::ₘ c)+y) := by
  obtain ⟨ij,ga⟩ := fits_cons.mp fa
  obtain ⟨il,gb⟩ := fits_cons.mp fb
  by_cases jl : j=l
  · subst l
    exact ⟨(i,j),a,b,fits_cons.mpr ⟨ij,fc⟩,ga,gb,rfl,rfl,by simpa [cons_add] using hk,
      reflL (by rw [cons_add]),reflL (by rw [cons_add])⟩
  by_cases al : Sum.inr l ∈ key a
  · obtain ⟨k,t,rfl⟩ := findR al
    obtain ⟨kl,gt⟩ := fits_cons.mp ga
    have kj := hr k l i j kl ij il
    refine ⟨(i,l),(k,j) ::ₘ t,b,fits_cons.mpr ⟨il,fc⟩,fits_cons.mpr ⟨kj,gt⟩,gb,
      by simp,rfl,?_,?_,reflL (by rw [cons_add])⟩
    · rw [cons_add,add_cons,cons_add,← hk,add_cons]
      ext v;simp only [key_cons,Finset.mem_insert];tauto
    · rw [cons_add,add_cons,add_cons]
      have h := rect_swap hr ij kl il (fits_add.mpr ⟨fc,gt⟩) (d:=d) (by simp at ha ⊢;omega)
      exact chain h (reflL (n:=0) rfl) (by decide)
  by_cases bj : Sum.inr j ∈ key b
  · obtain ⟨k,t,rfl⟩ := findR bj
    obtain ⟨kj,gt⟩ := fits_cons.mp gb
    have kl := hr k j i l kj il ij
    refine ⟨(i,j),a,(k,l) ::ₘ t,fits_cons.mpr ⟨ij,fc⟩,ga,fits_cons.mpr ⟨kl,gt⟩,
      rfl,by simp,?_,reflL (by rw [cons_add]),?_⟩
    · rw [cons_add,cons_add,add_cons,hk,add_cons]
      ext v;simp only [key_cons,Finset.mem_insert];tauto
    · rw [cons_add,add_cons,add_cons]
      have h := rect_swap hr il kj ij (fits_add.mpr ⟨fc,gt⟩) (d:=d) (by simp at hb ⊢;omega)
      exact chain h (reflL (n:=0) rfl) (by decide)
  have cj : Sum.inr j ∈ key c := by
    have h : Sum.inr j ∈ key ((i,l) ::ₘ (c+b)) := by rw [← hk];simp
    simpa [jl,bj] using h
  have cl : Sum.inr l ∈ key c := by
    have h : Sum.inr l ∈ key ((i,j) ::ₘ (c+a)) := by rw [hk];simp
    simpa [Ne.symm jl,al] using h
  refine ⟨(i,l),a,b,fits_cons.mpr ⟨il,fc⟩,ga,gb,rfl,rfl,?_,?_,reflL (by rw [cons_add])⟩
  · rw [cons_add,cons_add,← hk];simp [Finset.insert_eq_of_mem,cl,cj]
  · rw [cons_add]
    have h := toggle hr il (fits_cons.mpr ⟨ij,fits_add.mpr ⟨fc,ga⟩⟩) (by simp) (by simp [cl]) (d:=d) (by simpa using ha)
    rw [cons_swap] at h
    exact chain (flipL h) (toggle hr ij (fits_cons.mpr ⟨il,fits_add.mpr ⟨fc,ga⟩⟩)
      (by simp) (by simp [cj]) (by simpa using ha)) (by decide)

private theorem meetR (hr : Rect G) (fc : Fits G c)
    (fa : Fits G ((i,j) ::ₘ a)) (fb : Fits G ((k,j) ::ₘ b))
    (ha : c.card+a.card+1 ≤ d) (ci : Sum.inl i ∈ key c) (ck : Sum.inl k ∈ key c) :
    Link G d 2 ((i,j) ::ₘ (c+a)) ((k,j) ::ₘ (c+a)) := by
  obtain ⟨ij,ga⟩ := fits_cons.mp fa
  obtain ⟨kj,_⟩ := fits_cons.mp fb
  have h := toggle hr kj (fits_cons.mpr ⟨ij,fits_add.mpr ⟨fc,ga⟩⟩) (by simp [ck]) (by simp) (d:=d) (by simpa using ha)
  rw [cons_swap] at h
  exact chain (flipL h) (toggle hr ij (fits_cons.mpr ⟨kj,fits_add.mpr ⟨fc,ga⟩⟩)
    (by simp [ci]) (by simp) (by simpa using ha)) (by decide)

private theorem solve_pair (hr : Rect G) (fc : Fits G c) (fa : Fits G a) (fb : Fits G b)
    (ha : c.card+a.card ≤ d) (hb : c.card+b.card ≤ d) (hk : key (c+a)=key (c+b)) :
    Link G d (2*(a.card+b.card)) (c+a) (c+b) := by
  induction h : a.card + b.card using Nat.strong_induction_on generalizing a b c with
  | h N ih =>
    by_cases hl : ∃ i, Sum.inl i ∈ key a ∧ Sum.inl i ∈ key b
    · obtain ⟨i,u,v⟩ := hl
      obtain ⟨j,s,rfl⟩ := findL u
      obtain ⟨l,t,rfl⟩ := findL v
      simp only [add_cons,card_cons] at hk ha hb h ⊢
      obtain ⟨e,x,y,fe,fx,fy,hx,hy,hkey,la,lb⟩ := meetL hr fc fa fb (by omega) (by omega) hk
      have z := ih (x.card+y.card) (by omega) fe fx fy (by rw [card_cons];omega)
        (by rw [card_cons];omega) hkey rfl
      exact chain (chain la z (Nat.le_refl _)) (flipL lb) (by omega)
    have al : ∀ i, Sum.inl i ∈ key a → Sum.inl i ∈ key c := by
      intro i hi
      have u : Sum.inl i ∈ key (c+b) := by rw [← hk];simp [hi]
      rw [key_add] at u
      exact (Finset.mem_union.mp u).resolve_right (fun v => hl ⟨i,hi,v⟩)
    have bl : ∀ i, Sum.inl i ∈ key b → Sum.inl i ∈ key c := by
      intro i hi
      have u : Sum.inl i ∈ key (c+a) := by rw [hk];simp [hi]
      rw [key_add] at u
      exact (Finset.mem_union.mp u).resolve_right (fun v => hl ⟨i,v,hi⟩)
    cases a using Multiset.induction_on with
    | empty =>
      cases b using Multiset.induction_on with
      | empty => exact reflL rfl
      | cons e b _ =>
        obtain ⟨k,l⟩ := e
        simp only [add_zero,add_cons,card_cons,card_zero] at h hk hb ha ⊢
        have ck := bl k (by simp)
        have cl : Sum.inr l ∈ key c := by rw [hk];simp
        obtain ⟨kl,gb⟩ := fits_cons.mp fb
        have eq : key (c+0)=key (c+b) := by simpa [ck,cl,Finset.insert_eq_of_mem] using hk
        have z := ih (0+b.card) (by omega) fc fa gb (by simpa using ha) (by omega) eq rfl
        rw [add_zero] at z
        exact chain z (flipL (toggle hr kl (fits_add.mpr ⟨fc,gb⟩) (by simp [ck]) (by simp [cl])
          (by simp;omega))) (by simp at *;omega)
    | cons e a _ =>
      obtain ⟨i,j⟩ := e
      have ci := al i (by simp)
      simp only [add_cons,card_cons] at h hk ha ⊢
      by_cases hj : Sum.inr j ∈ key b
      · obtain ⟨k,t,rfl⟩ := findR hj
        have ck := bl k (by simp)
        simp only [add_cons,card_cons] at h hk hb ⊢
        have lm := meetR hr fc fa fb (d:=d) (by omega) ci ck
        obtain ⟨kj,gt⟩ := fits_cons.mp fb
        have eq : key (((k,j) ::ₘ c)+a)=key (((k,j) ::ₘ c)+t) := by
          simp only [cons_add]
          simpa [ci,ck,Finset.insert_eq_of_mem] using hk
        have z := ih (a.card+t.card) (by omega) (fits_cons.mpr ⟨kj,fc⟩) (fits_cons.mp fa).2 gt
          (by rw [card_cons];omega) (by rw [card_cons];omega) eq rfl
        rw [cons_add,cons_add] at z
        exact chain lm z (by omega)
      · have cj : Sum.inr j ∈ key c := by
          have u : Sum.inr j ∈ key (c+b) := by rw [← hk];simp
          simpa [hj] using u
        obtain ⟨ij,ga⟩ := fits_cons.mp fa
        have eq : key (c+a)=key (c+b) := by simpa [ci,cj,Finset.insert_eq_of_mem] using hk
        have z := ih (a.card+b.card) (by omega) fc ga fb (by omega) hb eq rfl
        exact chain (toggle hr ij (fits_add.mpr ⟨fc,ga⟩) (by simp [ci]) (by simp [cj])
          (by simp;omega)) z (by omega)

private theorem min_key {p : List Term} (ne : p ≠ []) :
    ∃ t ∈ p, ∀ u ∈ p, (key t).card ≤ (key u).card := by
  induction p with
  | nil => contradiction
  | cons s l ih =>
    by_cases e : l=[]
    · exact ⟨s,by simp,by simp [e]⟩
    obtain ⟨t,ht,mm⟩ := ih e
    by_cases b : (key s).card ≤ (key t).card
    · exact ⟨s,by simp,fun u hu => (List.mem_cons.mp hu).elim
        (fun e => by rw [e]) (fun h => b.trans (mm u h))⟩
    exact ⟨t,by simp [ht],fun u hu => (List.mem_cons.mp hu).elim (fun e => by rw [e];omega) (mm u)⟩

private theorem remove_pair {p : List Term} (ne : p ≠ []) (hv : Vanishes p) :
    ∃ s t q, p.Perm (s :: t :: q) ∧ key s = key t ∧ Vanishes q := by
  obtain ⟨s,hs,small⟩ := min_key ne
  have ps := List.perm_cons_erase hs
  let p' := p.erase s
  have one : ∃ t ∈ p', key t ⊆ key s := by
    by_contra! hn
    have z : p'.filter (fun t => decide (key t ⊆ key s)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht; simp [hn t ht]
    have u := hv (key s)
    rw [(ps.filter _).length_eq] at u
    simp [show p.erase s=p' from rfl,z] at u
  obtain ⟨t,ht,sub⟩ := one
  have pm := ps.trans (List.Perm.cons s (List.perm_cons_erase ht))
  have eq := Finset.eq_of_subset_of_card_le sub (small t (pm.mem_iff.mpr (by simp)))
  refine ⟨s,t,p'.erase t,pm,eq.symm,?_⟩
  intro a
  have u := hv a
  rw [(pm.filter _).length_eq] at u
  unfold p'
  by_cases h : key s ⊆ a <;> simp [eq,h] at u <;> omega

private theorem compose (hr : Rect G) {p : List Term} (hf : ∀ s ∈ p, Fits G s ∧ s.card ≤ d)
    (hv : Vanishes p) : ∃ w, Allowed G (d+1) w ∧ w.length ≤ 4*p.length*d ∧
      ∀ (R : Type) [CommRing R] [CharP R 2] (v : Env R), run v.strong w = (p.map (value v)).sum := by
  induction h : p.length using Nat.strong_induction_on generalizing p with
  | h N ih =>
    by_cases ne : p=[]
    · subst p; exact ⟨[],by simp [Allowed],by simp,fun R _ _ v => by simp [run]⟩
    obtain ⟨s,t,q,pm,kst,vq⟩ := remove_pair ne hv
    have len := pm.length_eq
    simp only [List.length_cons] at len
    have hf' : ∀ a ∈ s::t::q, Fits G a ∧ a.card ≤ d := fun a ha => hf a (pm.mem_iff.mpr ha)
    obtain ⟨fs,ds⟩ := hf' s (by simp)
    obtain ⟨ft,dt⟩ := hf' t (by simp)
    have pair := solve_pair hr (c:=0) (by simp [Fits]) fs ft (d:=d)
      (by simpa using ds) (by simpa using dt) (by simpa using kst)
    simp only [zero_add] at pair
    obtain ⟨x,fx,bx,gx⟩ := pair
    obtain ⟨y,fy,by',gy⟩ := ih q.length (by omega) (p:=q)
      (fun a ha => hf' a (by simp [ha])) vq rfl
    refine ⟨x++y,?_,?_,?_⟩
    · intro e he; exact (List.mem_append.mp he).elim (fx e) (fy e)
    · rw [List.length_append,← h,len]
      have e : 4*(q.length+1+1)*d=4*q.length*d+8*d := by ring
      rw [e];omega
    intro R _ _ v
    have u : run v.strong (x++y)=run v.strong x+run v.strong y := by simp [run]
    rw [u,gx,gy,(pm.map (value v)).sum_eq]
    simp [add_assoc]

theorem upper : Upper := by
  intro G d p hr hf hv
  obtain ⟨w,fw,bw,gw⟩ := compose hr hf hv
  refine ⟨w,fw,bw,?_⟩
  intro R _ _ v
  refine ⟨?_,gw R v⟩
  have h (m : ProofTerm) : value v.weak m.1 * m.2.eval v.weak = 0 := by
    cases m.2 <;> simp [Move.eval,Env.weak,boolPoly,swapPoly]
  exact List.sum_eq_zero (by intro y hy;obtain ⟨m,_,rfl⟩ := List.mem_map.mp hy;exact h m)
end P06EdgeLift.Biclique
namespace P06EdgeLift
theorem k23_dual_group11 : dualGroupReplay 11 = true := by decide
theorem k23_dual_group12 : dualGroupReplay 12 = true := by decide
theorem k23_dual_group13 : dualGroupReplay 13 = true := by decide
theorem k23_dual_group14 : dualGroupReplay 14 = true := by decide
theorem k23_dual_group15 : dualGroupReplay 15 = true := by decide
set_option maxRecDepth 10000 in
theorem k23_dual_group16 : dualGroupReplay 16 = true := by decide
set_option maxRecDepth 10000 in
theorem k23_dual_group17 : dualGroupReplay 17 = true := by decide
set_option maxRecDepth 10000 in
theorem k23_dual_group18 : dualGroupReplay 18 = true := by decide
set_option maxRecDepth 10000 in
theorem k23_dual_group19 : dualGroupReplay 19 = true := by decide
set_option maxRecDepth 10000 in
theorem k23_dual_group20 : dualGroupReplay 20 = true := by decide
set_option maxRecDepth 10000 in
theorem k23_dual_group21 : dualGroupReplay 21 = true := by decide

theorem k23_dual_replay : K23DualReplay :=
  ⟨k23_dual_group11, k23_dual_group12, k23_dual_group13,
    k23_dual_group14, k23_dual_group15, k23_dual_group16,
    k23_dual_group17, k23_dual_group18, k23_dual_group19,
    k23_dual_group20, k23_dual_group21⟩

theorem xorFold_append (xs ys : List Bool) :
    xorFold (xs ++ ys) = xor (xorFold xs) (xorFold ys) := by
  induction xs with
  | nil => simp [xorFold]
  | cons x xs ih =>
    change xor x (xorFold (xs ++ ys)) =
      xor (xor x (xorFold xs)) (xorFold ys)
    rw [ih]
    have ha : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by decide
    exact (ha x (xorFold xs) (xorFold ys)).symm

theorem xorFold_map_xor {α : Type} (xs : List α) (f g : α → Bool) :
    xorFold (xs.map fun x => xor (f x) (g x)) =
      xor (xorFold (xs.map f)) (xorFold (xs.map g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change xor (xor (f x) (g x))
        (xorFold (xs.map fun x => xor (f x) (g x))) =
      xor (xor (f x) (xorFold (xs.map f)))
        (xor (g x) (xorFold (xs.map g)))
    rw [ih]
    have hm : ∀ a b c d : Bool,
        xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
    exact hm (f x) (g x) (xorFold (xs.map f)) (xorFold (xs.map g))

theorem xorFold_const_false {α : Type} (xs : List α) :
    xorFold (xs.map fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change xor false (xorFold (xs.map fun _ => false)) = false
    rw [ih]
    rfl

theorem xorFold_swap {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Bool) :
    xorFold (xs.map fun x => xorFold (ys.map fun y => f x y)) =
      xorFold (ys.map fun y => xorFold (xs.map fun x => f x y)) := by
  induction xs with
  | nil =>
    change false = xorFold (ys.map fun _ => false)
    exact (xorFold_const_false ys).symm
  | cons x xs ih =>
    change xor (xorFold (ys.map fun y => f x y))
        (xorFold (xs.map fun x => xorFold (ys.map fun y => f x y))) =
      xorFold (ys.map fun y =>
        xor (f x y) (xorFold (xs.map fun x => f x y)))
    rw [ih, xorFold_map_xor]

theorem dualExponentCodes_nodup : dualExponentCodes.Nodup := by decide

theorem xorFold_mem_of_nodup {α : Type} [DecidableEq α]
    (xs : List α) (hn : xs.Nodup) (a : α) :
    xorFold (xs.map fun x => decide (a = x)) = decide (a ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hnot, htail⟩
    simp only [List.mem_cons]
    change xor (decide (a = x))
        (xorFold (xs.map fun x => decide (a = x))) =
      decide (a = x ∨ a ∈ xs)
    by_cases hax : a = x
    · subst x
      have hfalse : decide (a ∈ xs) = false := by simp [hnot]
      rw [ih htail]
      simp [hfalse]
    · have hxa : x ≠ a := fun hh => hax hh.symm
      rw [ih htail]
      simp [hax, hxa]

theorem coefficientDual_eq_direct (terms : List Nat) :
    coefficientDual terms = directPolynomialDual terms := by
  have h := xorFold_swap dualExponentCodes terms (fun c t => decide (t = c))
  have heq (t : Nat) :
      xorFold (dualExponentCodes.map fun c => decide (t = c)) =
        decide (t ∈ dualExponentCodes) := by
    simpa [eq_comm] using
      xorFold_mem_of_nodup dualExponentCodes dualExponentCodes_nodup t
  unfold coefficientDual directPolynomialDual coefficientParity
  rw [h]
  apply congrArg xorFold
  apply List.map_congr_left
  intro t ht
  exact heq t

theorem direct_expansion_eq_dualSource (cert : List (List K23Atom)) :
    directPolynomialDual (ordinaryExpansion cert) = dualSourceValue cert := by
  induction cert with
  | nil => rfl
  | cons w cert ih =>
    change xorFold ((expandK23Word w ++ ordinaryExpansion cert).map
        fun code => decide (code ∈ dualExponentCodes)) =
      xor (dualWordValue w) (dualSourceValue cert)
    rw [List.map_append, xorFold_append]
    change xor (directPolynomialDual (expandK23Word w))
        (directPolynomialDual (ordinaryExpansion cert)) =
      xor (dualWordValue w) (dualSourceValue cert)
    have hw : dualWordValue w =
        directPolynomialDual (expandK23Word w) := by
      simp [dualWordValue, directPolynomialDual, xorFold, List.foldr_map]
    rw [← hw, ← ih]

theorem coefficientDual_congr {p q : List Nat}
    (h : coefficientwiseEqual p q) : coefficientDual p = coefficientDual q := by
  unfold coefficientDual
  apply congrArg xorFold
  apply List.map_congr_left
  intro code hcode
  exact h code

theorem coefficient_dual_is_word_dual (cert : List (List K23Atom)) :
    coefficientDual (ordinaryExpansion cert) = dualSourceValue cert := by
  rw [coefficientDual_eq_direct, direct_expansion_eq_dualSource]


theorem dualGroupReplay_sound {n : Nat} (h : dualGroupReplay n = true)
    {w : List K23Atom} (hw : w ∈ dualGroupWords n) :
    dualWordValue w = false := by
  have hp := (List.all_eq_true.mp h) w hw
  cases hv : dualWordValue w <;> simp [hv] at hp ⊢

theorem k23_dual_canonical_word_zero (h : K23DualReplay)
    {w : List K23Atom} (hw : CanonicalSourceWord w) :
    dualWordValue w = false := by
  obtain ⟨i, hi, _, _⟩ := hw
  fin_cases i
  · exact dualGroupReplay_sound h.group11 hi
  · exact dualGroupReplay_sound h.group12 hi
  · exact dualGroupReplay_sound h.group13 hi
  · exact dualGroupReplay_sound h.group14 hi
  · exact dualGroupReplay_sound h.group15 hi
  · exact dualGroupReplay_sound h.group16 hi
  · exact dualGroupReplay_sound h.group17 hi
  · exact dualGroupReplay_sound h.group18 hi
  · exact dualGroupReplay_sound h.group19 hi
  · exact dualGroupReplay_sound h.group20 hi
  · exact dualGroupReplay_sound h.group21 hi

theorem k23_dual_source_sum_zero (h : K23DualReplay)
    (cert : List (List K23Atom))
    (hc : ∀ w ∈ cert, CanonicalSourceWord w) :
    dualSourceValue cert = false := by
  induction cert with
  | nil => rfl
  | cons w cert ih =>
    have hw := k23_dual_canonical_word_zero h (hc w (by simp))
    have hrest : ∀ v ∈ cert, CanonicalSourceWord v := by
      intro v hv
      exact hc v (by simp [hv])
    rw [dualSourceValue, hw, ih hrest]
    rfl

theorem k23_dual_excludes_canonical_source (h : K23DualReplay)
    (cert : List (List K23Atom))
    (hc : ∀ w ∈ cert, CanonicalSourceWord w) :
    dualSourceValue cert ≠ true := by
  rw [k23_dual_source_sum_zero h cert hc]
  decide
theorem k23_dual_target_source_value :
    dualSourceValue [[.u00, .u01, .u12], [.u00, .u11, .u12]] = true := by
  decide
theorem k23_dual_excludes_polynomial_identity (h : K23DualReplay)
    (cert : List (List K23Atom))
    (hc : ∀ w ∈ cert, CanonicalSourceWord w)
    (heq : coefficientwiseEqual (ordinaryExpansion cert)
      (ordinaryExpansion k23TargetWordTerms)) : False := by
  have hpoly := coefficientDual_congr heq
  rw [coefficient_dual_is_word_dual, coefficient_dual_is_word_dual] at hpoly
  have hcert := k23_dual_source_sum_zero h cert hc
  have htarget : dualSourceValue k23TargetWordTerms = true := by
    simpa [k23TargetWordTerms] using k23_dual_target_source_value
  rw [hcert, htarget] at hpoly
  cases hpoly


private def pos (a : K23Atom) := k23Atoms.idxOf a
private theorem rank (a : K23Atom) : k23AtomAt (pos a) = a ∧ pos a < 22 ∧ (isK23Source a ↔ 11 ≤ pos a) := by
  cases a <;> simp only [isK23Source] <;> decide

private theorem member {b s : ℕ} {w : List K23Atom} {a : K23Atom}
    (h : s≤pos a) (hb : pos a<b) {k : ℕ} (ht : w ∈ multisetsBound b (pos a) k) :
    a::w ∈ multisetsBound b s (k+1) := by
  rw [multisetsBound]
  refine List.mem_flatMap.mpr ⟨pos a-s,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le h,(rank a).1]
  exact List.mem_map.mpr ⟨w,ht,rfl⟩

private theorem normalized {w : List K23Atom}
    (hl : w.length ≤ 3) (hp : ∃ a∈w, isK23Source a)
    (ord : w.Pairwise (fun a b => pos a≤pos b)) : CanonicalSourceWord w := by
  suffices ∃ c, 11 ≤ pos c ∧ w ∈ dualGroupWords (pos c) by
    obtain ⟨c,e,u⟩ := this
    have r := (rank c).2.1
    exact ⟨⟨pos c-11,by omega⟩,by simpa [Nat.sub_add_cancel e] using u,hl,hp⟩
  obtain ⟨z,hz,src⟩ := hp
  have pz := (rank z).2.2.mp src
  match w with
  | [] => contradiction
  | [c] =>
    have e : z=c := by simpa using hz
    subst z;exact ⟨c,pz,by simp [dualGroupWords,(rank c).1]⟩
  | [b,c] =>
    have h : pos b≤pos c := by simpa using ord
    have hc : 11 ≤ pos c := by simp at hz;rcases hz with rfl|rfl <;> omega
    refine ⟨c,hc,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))⟩
    have bm : [b] ∈ multisetsBound (pos c+1) 0 1 := member (a:=b) (Nat.zero_le _) (by omega) (by simp [multisetsBound])
    exact List.mem_map.mpr ⟨[b],bm,by simp [(rank c).1]⟩
  | [a,b,c] =>
    simp at ord
    have hab : pos a≤pos b := by tauto
    have hbc : pos b≤pos c := by tauto
    have hc : 11 ≤ pos c := by simp at hz;rcases hz with rfl|rfl|rfl <;> omega
    refine ⟨c,hc,List.mem_append.mpr (Or.inr ?_)⟩
    have ab : [a,b] ∈ multisetsBound (pos c+1) 0 2 := member (a:=a) (Nat.zero_le _) (by omega)
      (member (a:=b) hab (by omega) (by simp [multisetsBound]))
    exact List.mem_map.mpr ⟨[a,b],ab,by simp [(rank c).1]⟩
  | _::_::_::_::_ => simp at hl;omega

private def sortW (w : List K23Atom) := w.insertionSort (fun a b => pos a ≤ pos b)
private theorem sort_perm (w : List K23Atom) : (sortW w).Perm w := List.perm_insertionSort _ _

private theorem norm_word (w : List K23Atom) (h : w.length≤3 ∧ ∃ a∈w,isK23Source a) :
    CanonicalSourceWord (sortW w) := by
  let r := fun a b => pos a ≤ pos b
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  letI : IsTrans K23Atom r := ⟨fun _ _ _ => le_trans⟩
  obtain ⟨a,ha,hs⟩ := h.2
  exact normalized ((sort_perm w).length_eq.trans_le h.1)
    ⟨a,(sort_perm w).mem_iff.mpr ha,hs⟩ (List.pairwise_insertionSort r w)

open Polynomial
private abbrev F := Polynomial (ZMod 2)
private noncomputable def weight (a : K23Atom) : F := X ^ (9 ^ pos a : ℕ)
private noncomputable def codes (s : List ℕ) : F := (s.map fun k => (X:F)^k).sum

private theorem code_atom {R : Type} [CommRing R] (W : ℕ → R)
    (h : ∀ n m, W n * W m = W (n+m)) (a : K23Atom) :
    ((atomMonomialCodes a).map W).sum = actual (fun b => W (9 ^ pos b)) a := by
  cases a <;> simp only [atomMonomialCodes,actual,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,h] <;> rfl

private theorem one_atom (a : K23Atom) : codes (atomMonomialCodes a) = actual weight a :=
  code_atom (fun i => (X:F)^i) (fun n m => (pow_add _ n m).symm) a

private theorem codes_append (s t : List ℕ) : codes (s++t) = codes s + codes t := by simp [codes]
private theorem codes_shift (i : ℕ) (t : List ℕ) : codes (t.map (i+·)) = X^i * codes t := by
  induction t with
  | nil => simp [codes]
  | cons a t ih =>
    change X^(i+a)+codes (t.map (i+·)) = X^i*(X^a+codes t)
    rw [ih,pow_add,mul_add]

private theorem codes_prod (s t : List ℕ) :
    codes (s.flatMap (fun i => t.map (i+·))) = codes s * codes t := by
  induction s with
  | nil => simp [codes]
  | cons a s ih =>
    rw [List.flatMap_cons,codes_append,ih,codes_shift]
    exact (add_mul _ _ _).symm

private theorem one_word (s : List K23Atom) :
    codes (expandK23Word s) = (s.map (actual weight)).prod := by
  induction s with
  | nil => simp [expandK23Word,codes]
  | cons a s ih => rw [expandK23Word,codes_prod,one_atom,ih,List.map_cons,List.prod_cons]

private theorem encoded (w : List (List K23Atom)) :
    codes (ordinaryExpansion w) = formula weight w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change codes (expandK23Word a ++ ordinaryExpansion w) = (a.map (actual weight)).prod + formula weight w
    rw [codes_append,one_word,ih]

private theorem parity_coeff (s : List ℕ) (k : ℕ) :
    (codes s).coeff k = if coefficientParity s k then 1 else 0 := by
  induction s with
  | nil => simp [codes,coefficientParity,xorFold]
  | cons a s ih =>
    have eq : coefficientParity (a::s) k = xor (decide (a=k)) (coefficientParity s k) := rfl
    change ((X:F)^a+codes s).coeff k = _
    rw [coeff_add,coeff_X_pow,ih,eq]
    by_cases h : a=k
    · subst a;cases e : coefficientParity s k <;> simp [CharTwo.add_self_eq_zero]
    · simp [h,Ne.symm h]

private theorem actual_target (f : K23Atom → F) :
    formula f k23TargetWordTerms = f .u00*f .u01*f .u12 + f .u00*f .u11*f .u12 := by
  simp [formula,k23TargetWordTerms,actual,mul_assoc]

private theorem codes_ext {s t : List ℕ} (h : codes s = codes t) : coefficientwiseEqual s t := by
  intro k
  have he := congrArg (fun P : F => P.coeff k) h
  simp only [parity_coeff] at he
  cases h1 : coefficientParity s k <;> cases h2 : coefficientParity t k <;> simp [h1,h2] at he ⊢

private theorem sorted_sum (w : List (List K23Atom)) (f : K23Atom → F) :
    formula f (w.map sortW) = formula f w := by
  unfold formula
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun t _ => ((sort_perm t).map _).prod_eq))

private theorem lower : Lower := by
  intro w hw eq
  let s := w.map sortW
  have hc : ∀ t∈s, CanonicalSourceWord t := by
    intro t ht;obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht;exact norm_word _ (hw a ha)
  apply k23_dual_excludes_polynomial_identity k23_dual_replay s hc
  have general (f : K23Atom → F) : formula f s = formula f k23TargetWordTerms := by
    unfold s
    rw [sorted_sum,actual_target,eq]
  have bridge (r t : List (List K23Atom)) (h : ∀ f : K23Atom → F, formula f r = formula f t) :
      coefficientwiseEqual (ordinaryExpansion r) (ordinaryExpansion t) :=
    codes_ext ((encoded r).trans ((h weight).trans (encoded t).symm))
  exact bridge s k23TargetWordTerms general

open Biclique in
private theorem cubic : Cubic := by
  let a : Term := (0,0) ::ₘ (0,1) ::ₘ (1,2) ::ₘ 0
  let b : Term := (0,0) ::ₘ (1,1) ::ₘ (1,2) ::ₘ 0
  have keyEq : key a=key b := by decide
  have zero : Vanishes [a,b] := by
    intro s; by_cases h : key b ⊆ s <;> simp [keyEq,h]
  let G : Graph := fun i j => i<2 ∧ j<3
  have hg : Rect G := fun _ _ _ _ h k _ => ⟨h.1,k.2⟩
  have valid : ∀ w ∈ [a,b], Fits G w ∧ w.card ≤ 3 := by simp [Fits,G,a,b];grind
  obtain ⟨w,ok,_,he⟩ := upper G 3 [a,b] hg valid zero
  refine ⟨w,ok,?_⟩
  intro R _ _ v
  obtain ⟨e1,e2⟩ := he R v
  exact ⟨e1,by simpa [value,a,b,mul_assoc] using e2⟩

end P06EdgeLift
open P06EdgeLift

theorem solution : P06EdgeLift.Biclique.Upper ∧ P06EdgeLift.Cubic ∧ P06EdgeLift.Lower := by
  exact ⟨Biclique.upper,cubic,lower⟩
