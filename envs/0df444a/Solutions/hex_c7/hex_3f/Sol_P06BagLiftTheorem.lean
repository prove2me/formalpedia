-- Prove2me | solution 1 for P06BagLiftTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:15:12.576664+00:00
-- url     : https://prove2.me/submissions/cb38cf85-0c12-4d30-9951-524a8176e959

import Definitions.hex_68.hex_3e.Def_P06BagLift
import Mathlib.Tactic.Ring

noncomputable section
namespace P06BagLift
open MvPolynomial
variable {V : Type} {n : ℕ}

private def Related (a : P V) (j g h : Jet V) : Prop :=
  j.val=g.val ∧ j.alt=h.val ∧ j.val=j.alt+a*j.dif

private theorem combine_rel {a : P V} {j g h k r s : Jet V}
    (hj : Related a j g h) (hk : Related a k r s) :
    Related a (combine j k) (combine g r) (combine h s) := by
  obtain ⟨u,v,w⟩ := hj
  obtain ⟨x,y,z⟩ := hk
  exact ⟨congrArg₂ (·*·) u x,congrArg₂ (·*·) v y,by simp only [combine,w,z];ring⟩

private theorem tape_rel {a : P V} {j g h : V → Jet V} (he : ∀ i, Related a (j i) (g i) (h i))
    (d : Tape V n) (i : Fin n) : Related a (walk j d i) (walk g d i) (walk h d i) := by
  induction d with
  | empty => exact Fin.elim0 i
  | push d gate ih =>
    cases i using Fin.cases with
    | succ i => simp only [walk,Fin.cons_succ]; exact ih i
    | zero =>
      simp only [walk,Fin.cons_zero]
      cases gate with
      | lit c => simp [Related,act]
      | var i => exact he i
      | mul x y => exact combine_rel (ih x) (ih y)
      | add x y =>
        obtain ⟨u,v,w⟩ := ih x
        obtain ⟨a',b',c'⟩ := ih y
        exact ⟨congrArg₂ (·+·) u a',congrArg₂ (·+·) v b',by simp only [act,w,c'];ring⟩

namespace Tree
variable [DecidableEq V] {t a b : Tree V} {x : V} {σ τ : V → Bool}

private theorem raw_rel {z : P V} {j g h : V → Jet V} (he : ∀ i, Related z (j i) (g i) (h i))
    (t : Tree V) : Related z (t.raw j) (t.raw g) (t.raw h) := by
  induction t with
  | leaf c => exact tape_rel he c.tape c.out
  | join a b ia ib => exact combine_rel ia ib
  | forget x a ih => exact ih

private theorem loc (hv : t.Valid) {f g : V → P V}
    (he : ∀ i ∈ t.inside ∪ t.bag, f i = g i) : t.valAt f = t.valAt g := by
  induction t with
  | leaf c => exact hv.2.1 f g he
  | join a b ia ib =>
    change a.valAt f * b.valAt f = a.valAt g * b.valAt g
    apply congrArg₂ (·*·)
    · apply ia hv.1; intro i hi; apply he i
      simp only [inside,bag,Finset.mem_union] at *; tauto
    · apply ib hv.2.1; intro i hi; apply he i
      simp only [inside,bag,Finset.mem_union] at *; tauto
  | forget x a ih =>
    apply ih hv.1
    intro i hi
    apply he
    by_cases e : i=x
    · simp [inside,e]
    · simpa [inside,bag,e] using hi

private theorem original_join (hv : (join a b).Valid) (σ : V → Bool) :
    (join a b).original σ = a.original σ * b.original σ := by
  change a.valAt ((join a b).env σ) * b.valAt ((join a b).env σ) = a.valAt (a.env σ) * b.valAt (b.env σ)
  apply congrArg₂ (·*·)
  · apply loc hv.1
    intro i hi
    by_cases e : i ∈ a.bag
    · simp [env,bag,e]
    · have h := Finset.disjoint_left.mp hv.2.2.2.1 ((Finset.mem_union.mp hi).resolve_right e)
      simp [env,bag,e,h]
  · apply loc hv.2.1
    intro i hi
    by_cases e : i ∈ b.bag
    · simp [env,bag,e]
    · have h := Finset.disjoint_left.mp hv.2.2.2.2 ((Finset.mem_union.mp hi).resolve_right e)
      simp [env,bag,e,h]

private theorem d0 (hv : t.Valid) (f : V → P V) (he : ∀ i, (f i).totalDegree ≤ 1) :
    (t.valAt f).totalDegree ≤ t.D := by
  induction t with
  | leaf c => exact (hv.2.2 (fun _ => false)).2 f he
  | join a b ia ib =>
    change (a.valAt f * b.valAt f).totalDegree ≤ a.D+b.D
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (ia hv.1) (ib hv.2.1))
  | forget _ _ ih => exact ih hv.1

private theorem deg_original (hv : t.Valid) (σ : V → Bool) : (t.original σ).totalDegree ≤ t.D := by
  apply d0 hv
  intro i
  unfold env bit
  split_ifs <;> simp

private theorem diff_identity (hx : x ∈ a.bag) (σ : V → Bool) (b : Bool) :
    (forget x a).original σ = a.original (Function.update σ x b) +
      (X x + bit b)*a.delta σ x b := by
  let j := fun i => if i=x then (⟨X x,bit b,1⟩ : Jet V) else constJet (a.env σ i)
  let g := fun i => constJet ((forget x a).env σ i)
  let h := fun i => constJet (a.env (Function.update σ x b) i)
  have hh (i : V) : Related (X x+bit b) (j i) (g i) (h i) := by
    by_cases e : i=x
    · subst i
      simp [Related,j,g,h,env,bag,hx,constJet,add_assoc,CharTwo.add_self_eq_zero,
        show bit b + (X x + bit b) = X x by rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]]
    · simp [Related,j,g,h,env,bag,e,constJet,Function.update_of_ne]
  obtain ⟨u,v,w⟩ := raw_rel hh a
  rw [u,v] at w
  exact w

private theorem diff_lt (hv : (forget x a).Valid) (σ : V → Bool) (b : Bool)
    (hn : a.delta σ x b ≠ 0) : (a.delta σ x b).totalDegree + 1 ≤ a.D := by
  have ep : (X x + bit b : P V).totalDegree = 1 := by
    cases b
    · simp [bit]
    · simp [bit,totalDegree_add_eq_left_of_totalDegree_lt]
  have nz : (X x + bit b : P V) ≠ 0 := by
    intro h;rw [h,totalDegree_zero] at ep;omega
  let z := a.original (Function.update σ x b)
  have eq : (X x+bit b)*a.delta σ x b = (forget x a).original σ + z := by
    rw [diff_identity hv.2.1];unfold z
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  have hd : ((X x+bit b)*a.delta σ x b).totalDegree ≤ a.D := by
    rw [eq]
    exact (totalDegree_add _ _).trans (max_le (deg_original hv _) (deg_original hv.1 _))
  rw [totalDegree_mul_of_isDomain nz hn,ep,add_comm] at hd
  exact hd

private theorem ml_mul {S T : Finset V} {f g : P V} (hf : Multi S f) (hg : Multi T g)
    (hd : Disjoint S T) : Multi (S ∪ T) (f*g) := by
  intro i
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add (hf i) (hg i)).trans
  by_cases he : i ∈ S
  · simp [he,Finset.disjoint_left.mp hd he]
  · by_cases h : i ∈ T <;> simp [he,h]

private theorem ml_interp {S : Finset V} {f g : P V} (hx : x ∉ S) (hf : Multi S f) (hg : Multi S g) :
    Multi (insert x S) ((1+X x)*f+X x*g) := by
  have h : Multi {x} (X x : P V) := fun i => by simp [degreeOf_X]
  have ha : Multi {x} (1+X x : P V) := fun i =>
    (degreeOf_add_le _ _ _).trans (max_le (by simp) (h i))
  have sep : Disjoint {x} S := by simpa
  rw [← Finset.singleton_union]
  exact fun i => (degreeOf_add_le _ _ _).trans (max_le (ml_mul ha hf sep i) (ml_mul h hg sep i))

private def Small (p : P V) (L : ℕ) := p ≠ 0 → p.totalDegree + 2 ≤ L

private theorem small_add {f g : P V} {d : ℕ} (hf : Small f d) (hg : Small g d) : Small (f+g) d := by
  by_cases e : f=0
  · simpa [e] using hg
  by_cases b : g=0
  · simpa [b] using hf
  intro _
  have := totalDegree_add f g
  have := hf e
  have := hg b
  omega

private theorem small_mul {f g : P V} {d : ℕ} (hf : Small f d) {L : ℕ}
    (h : d + g.totalDegree ≤ L) : Small (f*g) L := by
  intro e
  have h1 := hf (left_ne_zero_of_mul e)
  have := totalDegree_mul f g
  omega

private theorem share (t : Tree V) (h : ∀ i ∈ t.bag, σ i=τ i) : t.row σ=t.row τ := by
  have he {d : Tree V} {s t : V → Bool} (he : ∀ i ∈ d.bag,s i=t i) : d.env s=d.env t := by
    funext i; by_cases h : i ∈ d.bag
    · simp [env,h,he i h]
    · simp [env,h]
  induction t generalizing σ τ with
  | leaf c => simp only [row,original,he h]
  | join a b ia ib =>
    have ha : ∀ i ∈ a.bag, σ i=τ i := fun i hi => h i (Finset.mem_union_left _ hi)
    have hb : ∀ i ∈ b.bag, σ i=τ i := fun i hi => h i (Finset.mem_union_right _ hi)
    rw [row,row,ia ha,ib hb,original,original,he hb]
  | forget x a ih =>
    have ch (b : Bool) : ∀ i ∈ a.bag, Function.update σ x b i = Function.update τ x b i := by
      intro i hi
      by_cases e : i=x
      · simp [e]
      · simp [Function.update_of_ne e,h i (Finset.mem_erase.mpr ⟨e,hi⟩)]
    have dh (b : Bool) : a.delta σ x b=a.delta τ x b := by
      unfold delta
      congr 2
      funext i
      by_cases e : i=x
      · simp [e]
      · by_cases u : i ∈ a.bag
        · simp [env,e,u,h i (Finset.mem_erase.mpr ⟨e,u⟩)]
        · simp [env,e,u]
    rw [row,row,dh,dh,ih (ch false),ih (ch true)]

variable [Fintype V]

private theorem merge_linear (u v : Row V) (g : P V) :
    linear (merge u v g).coeff boolEq = linear u.coeff boolEq * g + u.rep * linear v.coeff boolEq := by
  simp only [linear,merge,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem interp_linear (u v : Row V) (x : V) (q : P V) :
    linear (interp x q u v).coeff boolEq = (1+X x)*linear u.coeff boolEq +
      X x*linear v.coeff boolEq + q*boolEq x := by
  simp [linear,interp,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum,ite_mul]

private theorem corrected {x : V} (p A B q r : P V) (h0 : p = A+X x*q)
    (h1 : p = B+(X x+1)*r) : p = (1+X x)*A+X x*B+(q+r)*boolEq x := by
  calc
    p = (1+X x)*p + X x*p := by rw [add_mul,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    _ = (1+X x)*(A+X x*q) + X x*(B+(X x+1)*r) := by rw [← h0,← h1]
    _ = _ := by unfold boolEq;ring

private theorem good (hv : t.Valid) (σ : V → Bool) : t.Good σ := by
  induction t generalizing σ with
  | leaf c =>
    refine ⟨(hv.2.2 σ).1, by simp [linear],by simp [row,linear],?_,?_⟩
    · exact (deg_original hv σ).trans (Nat.le_add_right _ _)
    · intro i; simp [row]
  | join a b ia ib =>
    obtain ⟨ma,_,ea,da,ca⟩ := ia hv.1 σ
    obtain ⟨mb,_,eb,db,cb⟩ := ib hv.2.1 σ
    have df := deg_original hv.2.1 σ
    refine ⟨ml_mul ma mb hv.2.2.1, by simp [linear],?_,?_,?_⟩
    · rw [original_join hv,row,merge_linear,ea,eb]
      simp only [merge];ring
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add da db).trans (by simp only [D,K];omega))
    · intro i
      simp only [row,merge,K,D]
      apply small_add
      · exact small_mul (ca i) (by omega)
      · rw [mul_comm]
        exact small_mul (cb i) (by omega)
  | forget x a ih =>
    let l := Function.update σ x false
    let r := Function.update σ x true
    obtain ⟨ml,_,el,dl,cl⟩ := ih hv.1 l
    obtain ⟨mr,_,er,dr,cr⟩ := ih hv.1 r
    have hx : (1+X x : P V).totalDegree ≤ 1 := (totalDegree_add _ _).trans (by simp)
    have hz : (X x : P V).totalDegree = 1 := totalDegree_X _
    refine ⟨ml_interp hv.2.2 ml mr,by simp [linear],?_,?_,?_⟩
    · have h0 := diff_identity hv.2.1 σ false
      have h1 := diff_identity hv.2.1 σ true
      simp only [bit,Bool.false_eq_true,↓reduceIte,add_zero] at h0 h1
      have he := corrected _ _ _ _ _ h0 h1
      rw [row,interp_linear,he,el,er]
      simp only [interp];ring
    · change ((1+X x)*(a.row l).rep + X x*(a.row r).rep).totalDegree ≤ a.D+(a.K+1)
      exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by omega))
        ((totalDegree_mul _ _).trans (by omega)))
    · intro i
      change Small ((1+X x)*(a.row l).coeff i + X x*(a.row r).coeff i +
        (if x=i then a.delta σ x false + a.delta σ x true else 0)) (a.D+(a.K+1))
      apply small_add
      · apply small_add
        · rw [mul_comm]; exact small_mul (cl i) (by omega)
        · rw [mul_comm]; exact small_mul (cr i) (by omega)
      · split
        · apply small_add
          · intro hn;have := diff_lt hv σ false hn;omega
          · intro hn;have := diff_lt hv σ true hn;omega
        · exact fun h => False.elim (h rfl)

private theorem card_le (t : Tree V) : t.bag.card ≤ t.width := by
  induction t with
  | leaf c => exact le_rfl
  | join a b _ _ => exact le_max_left _ _
  | forget x a ih => exact (Finset.card_le_card (Finset.erase_subset _ _)).trans ih

private theorem cap_work (t : Tree V) (w s : ℕ) (hw : t.width ≤ w) (hs : t.size ≤ s) :
    t.work ≤ 2^w * t.size * (10*s+7+4*Fintype.card V) := by
  let L := 10*s+7+4*Fintype.card V
  have hrow {r q : ℕ} (hr : r ≤ w) (hq : q ≤ L) : 2^r * q ≤ 2^w * L :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) hq
  change t.work ≤ 2^w * t.size * L
  induction t with
  | leaf c =>
    simp only [work,size] at *
    refine (hrow hw (by unfold L;omega)).trans ?_
    exact Nat.mul_le_mul_right L (by simpa using (Nat.mul_le_mul_left (2^w) (show 1 ≤ c.n+1 by omega)))
  | join a b ia ib =>
    simp only [width,size,work,max_le_iff] at hw hs ⊢
    have ha := ia hw.2.1 (by omega)
    have hb := ib hw.2.2 (by omega)
    have hg := hrow (q:=2+3*Fintype.card V) hw.1 (by unfold L;omega)
    exact (Nat.add_le_add (Nat.add_le_add ha hb) hg).trans_eq (by ring)
  | forget x a ih =>
    simp only [size,width,work] at hs hw ⊢
    have h := ih hw (by omega)
    have hg := hrow (q:=10*a.size+7+4*Fintype.card V)
      ((card_le (forget x a)).trans hw) (by unfold L;omega)
    exact (Nat.add_le_add h hg).trans_eq (by ring)

end Tree
end P06BagLift
open P06BagLift

theorem solution : ∀ (V : Type) [DecidableEq V] [Fintype V] (t : P06BagLift.Tree V), t.Valid → t.Result := by
  intro V _ _ t ht
  exact ⟨Tree.good ht,fun _ _ => Tree.share t,by simp [Fintype.card_fun],
    Tree.cap_work t _ _ le_rfl le_rfl⟩
