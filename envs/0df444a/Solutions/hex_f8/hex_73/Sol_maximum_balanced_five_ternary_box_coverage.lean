-- Prove2me | solution 1 for maximum_balanced_five_ternary_box_coverage
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:42:29.830166+00:00
-- url     : https://prove2.me/submissions/3c677e5e-15df-47a2-9a77-e457bb0970bc

import Definitions.hex_ab.hex_45.Def_B66P0901
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace P0901

private def subs (j : ℕ) : Finset (Finset Label) := Finset.univ.powersetCard j
private def allowed (c : Column) (T : Finset Label) : Finset Symbol :=
  Finset.univ.filter fun x => ∀ v∈T,x≠c v
private def agree (c : Column) (A : Finset Label) : Prop := ∀ v∈A,∀ w∈A,c v=c w
private instance (c : Column) (A : Finset Label) : Decidable (agree c A) :=
  inferInstanceAs (Decidable (∀ v∈A,∀ w∈A,c v=c w))
private def compatibles (c : Column) : Finset (Finset Label) := (subs 3).filter fun T => (allowed c T).card≠0
private def inside (T : Finset Label) : Finset (Finset Label) := (subs 2).filter fun A => A⊆T

private theorem nParts : (subs 1).card=5 ∧ (subs 2).card=10 ∧ (subs 3).card=10 := by decide
private theorem singleAllowed : ∀ c : Column, ∀ A∈subs 1,(allowed c A).card=2 := by decide
private theorem pairAllowed : ∀ c : Column, ∀ A∈subs 2,
    (allowed c A).card=(if agree c A then 2 else 1) := by decide
private theorem colFacts : ∀ c : Column, balanced c →
    ((subs 2).filter (agree c)).card=2 ∧
    (compatibles c).card=6 ∧
    (∀ T∈subs 3,(allowed c T).card≤1) ∧
    (∀ T∈subs 3,(inside T).card=3) ∧
    (∀ T∈compatibles c, ((inside T).filter (agree c)).card=1) := by decide

private def times {d : ℕ} (c : Layout d) (A : Finset Label) : ℕ :=
  (Finset.univ.filter fun j : Fin d => agree (c j) A).card
private def N {d : ℕ} (c : Layout d) (k : ℕ) : ℕ := ∑ A∈subs k,(overlap c A).card

private theorem card_ite {α : Type*} (A : Finset α) (p : α→Prop) [DecidablePred p] :
    (A.filter p).card=∑ x∈A,if p x then (1:ℕ) else 0 := by simp [←Finset.sum_filter]

private theorem product {d : ℕ} (c : Layout d) (A : Finset Label) :
    (overlap c A).card = ∏ j, (allowed (c j) A).card := by
  rw [←Fintype.card_piFinset (fun j => allowed (c j) A)]
  congr 1
  ext x
  have l : x∈overlap c A ↔ ∀ v∈A,∀ j,x j≠c j v := by
    unfold overlap
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩⟩
  have r : x∈Fintype.piFinset (fun j => allowed (c j) A) ↔ ∀ j,∀ v∈A,x j≠c j v := by
    simp [Fintype.mem_piFinset,allowed]
  rw [l,r]
  exact ⟨fun H j v hv => H v hv j,fun H v hv j => H j v hv⟩

private theorem nOne {d : ℕ} (c : Layout d) : N c 1=5*2^d := by
  unfold N
  have f (A : Finset Label) (h : A∈subs 1) : (overlap c A).card=2^d := by
    rw [product]
    simp [singleAllowed _ A h]
  rw [Finset.sum_congr rfl f,Finset.sum_const,nsmul_eq_mul,nParts.1]
  norm_num

private theorem pairValue {d : ℕ} (c : Layout d) {A : Finset Label} (h : A∈subs 2) :
    (overlap c A).card=2^(times c A) := by
  rw [product]
  simp only [pairAllowed _ A h]
  rw [Finset.prod_ite]
  simp [times]

private theorem agreements {d : ℕ} (c : Layout d) (h : ∀ j,balanced (c j)) :
    (∑ A∈subs 2,times c A)=2*d := by
  simp only [times,card_ite]
  rw [Finset.sum_comm]
  simp_rw [←card_ite,(colFacts _ (h _)).1]
  simp [mul_comm]

private theorem tripleZeroOrOne {d : ℕ} (c : Layout d) (h : ∀ j,balanced (c j)) {T : Finset Label}
    (ht : T∈subs 3) : (overlap c T).card≤1 := by
  rw [product]
  calc
    _ ≤ ∏ _j : Fin d,(1:ℕ) := Finset.prod_le_prod' (fun j _ => (colFacts _ (h j)).2.2.1 T ht)
    _ = 1 := by simp

private theorem tripleNonzero {d : ℕ} (c : Layout d) {T : Finset Label}
    (h : (overlap c T).card≠0) (j : Fin d) : (allowed (c j) T).card≠0 := by
  intro e
  exact h ((product c T).trans (Finset.prod_eq_zero (Finset.mem_univ j) e))

private theorem tripleCost {d : ℕ} (c : Layout d) (h : ∀ j,balanced (c j)) {T : Finset Label}
    (ht : T∈subs 3) (nz : (overlap c T).card≠0) : (∑ A∈inside T,times c A)=d := by
  have col (j : Fin d) : ((inside T).filter (agree (c j))).card=1 :=
    (colFacts _ (h j)).2.2.2.2 _ (Finset.mem_filter.mpr ⟨ht,tripleNonzero c nz j⟩)
  simp only [times,card_ite]
  rw [Finset.sum_comm]
  simp_rw [←card_ite,col]
  simp

private theorem nThree {d : ℕ} (dpos : 0<d) (c : Layout d) (h : ∀ j,balanced (c j)) : N c 3≤6 := by
  let j : Fin d := ⟨0,dpos⟩
  have nh (T : Finset Label) (ht : T∈subs 3) : (overlap c T).card ≤
      if (allowed (c j) T).card≠0 then 1 else 0 := by
    split
    · exact tripleZeroOrOne c h ht
    · rename_i nn
      have e : ¬((overlap c T).card≠0) := fun a => nn (tripleNonzero c a j)
      simp_all
  calc
    N c 3 ≤ ∑ T∈subs 3, if (allowed (c j) T).card≠0 then 1 else 0 := Finset.sum_le_sum nh
    _ = 6 := (card_ite _ _).symm.trans (colFacts _ (h j)).2.1

private def boxesAt {d : ℕ} (c : Layout d) (x : Word d) : Finset Label := Finset.univ.filter (fits c x)

private theorem counted {d : ℕ} (c : Layout d) (k : ℕ) : N c k=∑ x : Word d,(boxesAt c x).card.choose k := by
  unfold N overlap
  simp only [card_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [←card_ite,←Finset.card_powersetCard]
  congr 1
  ext T
  simp only [subs,boxesAt,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨h,H⟩
    exact ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,H v hv⟩,h⟩
  · rintro ⟨H,h⟩
    exact ⟨h,fun v hv => (Finset.mem_filter.mp (H hv)).2⟩

private theorem coverCount {d : ℕ} (c : Layout d) :
    (covered c).card=∑ x : Word d, if 0<(boxesAt c x).card then 1 else 0 := by
  unfold covered
  rw [card_ite]
  apply Finset.sum_congr rfl
  intro x _
  have e : (∃ v,fits c x v) ↔ 0<(boxesAt c x).card := by simp [Finset.card_pos,boxesAt,Finset.Nonempty]
  simp [e]

private theorem bonferroni {d : ℕ} (c : Layout d) :
    ((covered c).card:ℤ)≤(N c 1:ℤ)-(N c 2:ℤ)+(N c 3:ℤ) := by
  rw [coverCount,counted,counted,counted]
  push_cast
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have n : (boxesAt c x).card≤5 := by simpa using (boxesAt c x).card_le_univ
  generalize (boxesAt c x).card = k at n ⊢
  interval_cases k <;> decide

private theorem twoExact {d : ℕ} (c : Layout d) (h : ∀ T∈subs 3,(overlap c T).card=0) :
    ((covered c).card:ℤ)=(N c 1:ℤ)-(N c 2:ℤ) := by
  rw [coverCount,counted,counted]
  push_cast
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have n : (boxesAt c x).card≤2 := by
    by_contra! e
    obtain ⟨T,sub,cr⟩ := Finset.exists_subset_card_eq (show 3≤(boxesAt c x).card by omega)
    have ht : T∈subs 3 := by simp [subs,cr]
    have mx : x∈overlap c T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v hv => ?_⟩
      exact (Finset.mem_filter.mp (sub hv)).2
    exact (Finset.card_pos.mpr ⟨x,mx⟩).ne' (h T ht)
  generalize (boxesAt c x).card = k at n ⊢
  interval_cases k <;> decide

private theorem pow2ge (e : ℕ) : (2:ℤ)^e ≥ 2*(e:ℤ) := by
  induction e with
  | zero => decide
  | succ e I =>
    rcases e with _|e
    · decide
    · simp only [pow_succ, Nat.cast_succ] at I ⊢
      have e0 : 0≤(e:ℤ) := Int.natCast_nonneg e
      linarith

private def lin (m t : ℕ) : ℤ := (2:ℤ)^m*(1+(t:ℤ)-(m:ℤ))
private def extra (m t : ℕ) : ℤ := max 0 ((t:ℤ)-(m:ℤ)-1)

private theorem powerSupport (m t : ℕ) : lin m t+(2:ℤ)^m*extra m t≤(2:ℤ)^t := by
  have P : 0≤(2:ℤ)^m := pow_nonneg (by decide) _
  by_cases h : m≤t
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    unfold lin extra
    rw [pow_add]
    push_cast
    simp only [show ∀ (a b : ℤ), 1+(a+b)-a=1+b by intros; ring,
      show ∀ a b : ℤ, a+b-a-1=b-1 by intros; ring,←mul_add]
    apply mul_le_mul_of_nonneg_left _ P
    rcases e with _|n
    · decide
    · have H := pow2ge (n+1)
      have E : 0≤((n+1:ℕ):ℤ)-1 := by omega
      rw [max_eq_right E]
      linarith
  · have h' : (t:ℤ)<(m:ℤ) := by exact_mod_cast Nat.lt_of_not_ge h
    have p : 1+(t:ℤ)-(m:ℤ)≤0 := by omega
    have q : (t:ℤ)-(m:ℤ)-1≤0 := by omega
    unfold lin extra
    rw [max_eq_left q,mul_zero,add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos P p).trans (pow_nonneg (by decide) _)

private theorem sharpPower (t : ℕ) (h : 4≤t) : (2:ℤ)^t-2*(t:ℤ)≥8 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero => decide
  | succ n IH =>
    rw [Nat.add_succ,pow_succ,Nat.cast_succ]
    have h : 0≤((4+n:ℕ):ℤ) := Int.natCast_nonneg _
    linarith

private theorem linearSum {d : ℕ} (c : Layout d) (h : ∀ j,balanced (c j)) :
    (∑ A∈subs 2,lin (d/5) (times c A))=((10+2*(d%5))*2^(d/5):ℤ) := by
  unfold lin
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nParts.2.1,nsmul_eq_mul,
    mul_one,←Nat.cast_sum,agreements c h]
  have D : ((d%5:ℕ):ℤ)+5*((d/5:ℕ):ℤ)=(d:ℤ) := by exact_mod_cast Nat.mod_add_div d 5
  push_cast at D ⊢
  have E : (10:ℤ)+2*(d:ℤ)-10*((d:ℤ)/5)=10+2*((d:ℤ)%5) := by linarith only [D]
  rw [E]
  ring

private theorem pairSum {d : ℕ} (c : Layout d) : (N c 2:ℤ)=∑ A∈subs 2, (2:ℤ)^(times c A) := by
  unfold N
  push_cast
  exact Finset.sum_congr rfl (fun A ha => by rw [pairValue c ha]; push_cast; rfl)

private theorem pairBound {d : ℕ} (c : Layout d) (h : ∀ j,balanced (c j)) :
    ((10+2*(d%5))*2^(d/5):ℤ) + (2:ℤ)^(d/5)*∑ A∈subs 2,extra (d/5) (times c A) ≤ (N c 2:ℤ) := by
  have Z := Finset.sum_le_sum (s:=subs 2) (fun A _ => powerSupport (d/5) (times c A))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,linearSum c h,←pairSum c] at Z
  exact Z

private theorem payTen (c : Layout 10) (h : ∀ j,balanced (c j)) {T : Finset Label}
    (ht : T∈subs 3) (hz : (overlap c T).card≠0) : (N c 2:ℤ)≥48 := by
  have s := tripleCost c h ht hz
  have k : (inside T).card=3 := (colFacts (c 0) (h 0)).2.2.2.1 T ht
  have p : ∃ A∈inside T,4≤times c A := by
    by_contra! q
    have := Finset.sum_le_sum (s:=inside T) (f:=times c) (g:=fun _ => 3)
      (fun A A0 => by have := q A A0; omega)
    rw [s,Finset.sum_const,nsmul_eq_mul,k] at this
    omega
  obtain ⟨A,ha,dp⟩ := p
  have aim : A∈subs 2 := (Finset.mem_filter.mp ha).1
  have e : 8≤∑ B∈subs 2,((2:ℤ)^(times c B)-2*(times c B:ℤ)) :=
    (sharpPower _ dp).trans (Finset.single_le_sum (fun B _ => sub_nonneg.mpr (pow2ge (times c B))) aim)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,agreements c h] at e
  rw [pairSum c]
  norm_num at e
  linarith

private theorem payLater {d : ℕ} (hD : 11≤d) (c : Layout d) (h : ∀ j,balanced (c j)) {T : Finset Label}
    (ht : T∈subs 3) (hz : (overlap c T).card≠0) :
    (N c 2:ℤ) ≥ ((10+2*(d%5))*2^(d/5):ℤ)+8 := by
  let m := d/5
  have m2 : 2≤m := by omega
  have col0 : 0<d := by omega
  have k : (inside T).card=3 := (colFacts (c ⟨0,col0⟩) (h ⟨0,col0⟩)).2.2.2.1 T ht
  have s := tripleCost c h ht hz
  have z : 2≤∑ A∈subs 2,extra m (times c A) := by
    have ord : (∑ A∈inside T,((times c A:ℤ)-(m:ℤ)-1))≤∑ A∈inside T,extra m (times c A) :=
      Finset.sum_le_sum (fun _ _ => le_max_right _ _)
    have sub : inside T⊆subs 2 := fun _ h => (Finset.mem_filter.mp h).1
    have O := Finset.sum_le_sum_of_subset_of_nonneg sub (fun A _ _ => le_max_left (0:ℤ) ((times c A:ℤ)-(m:ℤ)-1))
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Nat.cast_sum,s,Finset.sum_const,Finset.sum_const,k] at ord
    have D : (2:ℤ)≤(d:ℤ)-3*(m:ℤ)-3 := by
      unfold m
      omega
    have R : (d:ℤ)-3*(m:ℤ)-3≤∑ A∈inside T,extra m (times c A) := by
      simpa [nsmul_eq_mul] using ord
    exact D.trans (R.trans O)
  have pow : (4:ℤ)≤(2:ℤ)^m := by
    obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le m2
    rw [eq,pow_add]
    have p : (1:ℤ)≤(2:ℤ)^n := one_le_pow₀ (show (1:ℤ)≤2 by decide)
    norm_num
    linarith
  have e : 8≤(2:ℤ)^m*∑ A∈subs 2,extra m (times c A) := by nlinarith only [z,pow,mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr pow)]
  have L := pairBound c h
  change ((10+2*(d%5))*2^(d/5):ℤ) + (2:ℤ)^m*∑ A∈subs 2,extra m (times c A) ≤ (N c 2:ℤ) at L
  linarith only [L,e]

private theorem maxUpper {d : ℕ} (hD : 10≤d) (c : Layout d) (h : ∀ j,balanced (c j)) : (covered c).card≤bound d := by
  have pd := pairBound c h
  have ne : 0≤(2:ℤ)^(d/5)*∑ A∈subs 2,extra (d/5) (times c A) :=
    mul_nonneg (pow_nonneg (by decide) _) (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  have pd' : ((10+2*(d%5))*2^(d/5):ℤ)≤(N c 2:ℤ) := by linarith
  have b := bonferroni c
  rw [nOne c] at b
  have b3 := nThree (by omega : 0<d) c h
  suffices H : ((covered c).card:ℤ)≤(5*2^d:ℤ)-((10+2*(d%5))*2^(d/5):ℤ) by
    have H' : (((covered c).card+(10+2*(d%5))*2^(d/5):ℕ):ℤ) ≤ ((5*2^d:ℕ):ℤ) := by
      push_cast at H ⊢
      linarith only [H]
    have D : (covered c).card+(10+2*(d%5))*2^(d/5)≤5*2^d := by exact_mod_cast H'
    unfold bound
    omega
  by_cases T : ∃ T∈subs 3,(overlap c T).card≠0
  · obtain ⟨T,ht,hz⟩ := T
    have S : (N c 2:ℤ)≥((10+2*(d%5))*2^(d/5):ℤ)+8 := by
      by_cases e : d=10
      · subst d
        have v := payTen c h ht hz
        norm_num at *
        exact v
      · exact payLater (by omega) c h ht hz
    have B3 : (N c 3:ℤ)≤6 := by exact_mod_cast b3
    push_cast at b
    linarith
  · push Not at T
    have E := twoExact c T
    rw [nOne c] at E
    push_cast at E
    linarith

private def cycle (j v : Fin 5) : Symbol :=
  let δ := (v.val+5-j.val)%5
  if δ=0 then 2 else if δ=1 ∨ δ=4 then 0 else 1
private theorem cycleBalance : ∀ j : Fin 5,balanced (cycle j) := by decide
private theorem cycleAgrees : ∀ A∈subs 2, ∃ j : Fin 5, ∀ k : Fin 5, agree (cycle k) A ↔ k=j := by decide
private theorem cycleTriples : ∀ A∈subs 3, ∃ j : Fin 5, (allowed (cycle j) A).card=0 := by decide

private noncomputable def index (d : ℕ) : Fin d ≃ (Fin (d/5)×Fin 5) ⊕ Fin (d%5) :=
  (Fintype.equivFinOfCardEq (by simpa [Fintype.card_sum,Fintype.card_prod,mul_comm,add_comm] using Nat.mod_add_div d 5)).symm

private def matchId {d : ℕ} : (Fin (d/5)×Fin 5) ⊕ Fin (d%5) → Fin 5
  | .inl j => j.2
  | .inr k => Fin.castLE ((Nat.mod_lt d (by decide : 0<5)).le) k

private noncomputable def exampleLayout (d : ℕ) : Layout d := fun j => cycle (matchId (index d j))

private theorem exactTimes {d : ℕ} {A : Finset Label} (h : A∈subs 2) :
    ∃ j : Fin 5, times (exampleLayout d) A=d/5+(if j.val<d%5 then 1 else 0) := by
  obtain ⟨j,E⟩ := cycleAgrees A h
  refine ⟨j,?_⟩
  unfold times
  rw [card_ite,←(index d).symm.sum_comp (fun k => if agree (exampleLayout d k) A then (1:ℕ) else 0),Fintype.sum_sum_type]
  simp only [exampleLayout,Equiv.apply_symm_apply,E,matchId,Fintype.sum_prod_type]
  have Z : (∑ k : Fin (d%5), if Fin.castLE ((Nat.mod_lt d (by decide : 0<5)).le) k=j then (1:ℕ) else 0)=
      if j.val<d%5 then 1 else 0 := by
    by_cases C : j.val<d%5
    · have I : ∀ k : Fin (d%5), Fin.castLE ((Nat.mod_lt d (by decide : 0<5)).le) k=j ↔ k=(⟨j.val,C⟩ : Fin (d%5)) := by
        intro k; constructor <;> intro g
        · apply Fin.ext
          exact congrArg (fun z : Fin 5 => z.val) g
        · apply Fin.ext
          exact congrArg (fun z : Fin (d%5) => z.val) g
      simp [I,C]
    · have I (k : Fin (d%5)) : Fin.castLE ((Nat.mod_lt d (by decide : 0<5)).le) k≠j := by
        intro E
        exact C (congrArg Fin.val E ▸ k.isLt)
      simp [I,C]
  rw [Z]
  simp

private theorem attained {d : ℕ} (hD : 10≤d) : (covered (exampleLayout d)).card=bound d := by
  let c := exampleLayout d
  change (covered c).card=bound d
  have h (k : Fin d) : balanced (c k) := cycleBalance _
  have tr (T : Finset Label) (ht : T∈subs 3) : (overlap c T).card=0 := by
    obtain ⟨j,hj⟩ := cycleTriples T ht
    let k := (index d).symm (.inl (⟨0,by omega⟩,j))
    have e : (allowed (c k) T).card=0 := by simpa [c,k,exampleLayout,matchId] using hj
    exact (product c T).trans (Finset.prod_eq_zero (Finset.mem_univ k) e)
  have P : (N c 2:ℤ)=((10+2*(d%5))*2^(d/5):ℤ) := by
    have ht (A : Finset Label) (ha : A∈subs 2) : (2:ℤ)^(times c A)=lin (d/5) (times c A) := by
      obtain ⟨j,J⟩ := exactTimes ha
      change times c A=_ at J
      rw [J]
      by_cases p : j.val<d%5 <;> simp [p,lin,pow_succ] <;> ring
    unfold N
    push_cast
    calc
      (∑ A∈subs 2, ((overlap c A).card:ℤ)) = ∑ A∈subs 2,lin (d/5) (times c A) := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [pairValue c hA]
        exact_mod_cast ht A hA
      _ = _ := linearSum c h
  have H := twoExact c tr
  rw [nOne c,P] at H
  have H' : (((covered c).card+(10+2*(d%5))*2^(d/5):ℕ):ℤ) = ((5*2^d:ℕ):ℤ) := by
    push_cast at H ⊢
    linarith only [H]
  have H'' : (covered c).card+(10+2*(d%5))*2^(d/5)=5*2^d := by exact_mod_cast H'
  unfold bound
  omega

end P0901

open P0901

theorem solution (d : ℕ) (hd : 10≤d) :
    IsGreatest {n : ℕ | ∃ c : Layout d, (∀ j,balanced (c j)) ∧ (covered c).card=n} (bound d) := by
  refine ⟨⟨P0901.exampleLayout d,fun _ => P0901.cycleBalance _,P0901.attained hd⟩,?_⟩
  rintro n ⟨c,h,rfl⟩
  exact P0901.maxUpper hd c h
