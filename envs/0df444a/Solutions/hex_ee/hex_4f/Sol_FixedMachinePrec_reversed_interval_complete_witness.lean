-- Prove2me | solution 1 for FixedMachinePrec.reversed_interval_complete_witness
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T09:57:07.900256+00:00
-- url     : https://prove2.me/submissions/e6cb5afb-b5a0-408d-978f-0e69d726735c

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_a0.hex_58.Thm_FixedMachinePrec_replace_middle_block

open FixedMachinePrec





private theorem full_count {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : W.card = m*S.length := by
  obtain ⟨hslot,hdis,hu,horder⟩ := hs
  clear horder
  rw [← hu]; clear hu
  induction S with
  | nil => simp
  | cons a s ih =>
    have hd := List.pairwise_cons.mp hdis
    have dj : Disjoint a (s.foldr (· ∪ ·) ∅) := by
      have aux (l : List (Finset (Fin N))) (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (l.foldr (· ∪ ·) ∅) := by
        induction l with
        | nil => simp
        | cons b l ih => simp [h b (by simp),ih (fun c hc => h c (by simp [hc]))]
      exact aux _ hd.1
    simp only [List.foldr_cons,Finset.card_union_of_disjoint dj,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [(hslot a (by simp)).1,ih (fun b hb => hslot b (by simp [hb])) hd.2,Nat.add_comm]



private def beforeSlot {N} (p : Fin N → Fin N → Prop) (a b : Finset (Fin N)) :=
  Disjoint a b ∧ ∀ x ∈ a, ∀ y ∈ b, ¬p y x

private theorem full_iff {N m} {p : Fin N → Fin N → Prop} {W S} : IsFullSchedule p m W S ↔
    (∀ a ∈ S, a.card = m ∧ IsAntichainSet p a) ∧ S.Pairwise (beforeSlot p) ∧ unionSlots S = W := by
  constructor
  · rintro ⟨hslots,hd,hu,ho⟩
    refine ⟨hslots,List.pairwise_iff_getElem.mpr ?_,hu⟩
    intro i j hi hj hij
    exact ⟨List.pairwise_iff_getElem.mp hd i j hi hj hij,fun x hx y hy hp => hij.asymm (ho j i hj hi y x hy hx hp)⟩
  · rintro ⟨hslots,hw,hu⟩
    refine ⟨hslots,hw.imp (fun h => h.1),hu,?_⟩
    intro i j hi hj x y hx hy hxy
    by_contra! rev
    rcases rev.eq_or_lt with e | e
    · subst j; exact (hslots _ (List.getElem_mem hi)).2 _ hx _ hy hxy
    · exact (List.pairwise_iff_getElem.mp hw j i hj hi e).2 y hy x hx hxy

private theorem union_mem {N} (S : List (Finset (Fin N))) (x) : x ∈ unionSlots S ↔ ∃ a ∈ S, x ∈ a := by
  unfold unionSlots; induction S with | nil => simp | cons a s ih => simp [ih]

private theorem reverse_full {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : IsFullSchedule (fun x y => p y x) m W S.reverse := by
  obtain ⟨slots,order,cover⟩ := full_iff.mp hs
  apply full_iff.mpr
  refine ⟨?_,List.pairwise_reverse.mpr (order.imp ?_),?_⟩
  · intro A hA; obtain ⟨card,anti⟩ := slots A (List.mem_reverse.mp hA);exact ⟨card,fun x hx y hy => anti y hy x hx⟩
  · intro a b h;exact ⟨h.1.symm,fun x hx y hy => h.2 y hy x hx⟩
  · rw [← cover];ext x;simp only [union_mem,List.mem_reverse]


private theorem slot_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {i} (hi : i < s.length) {x} (hx : x ∈ s[i]) : localTime s x = i+1 := by
  unfold localTime
  congr 1
  apply (List.findIdx_eq hi).mpr
  refine ⟨decide_eq_true hx,?_⟩
  intro j hj; simp only [decide_eq_false_iff_not]
  exact fun h => Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j i (hj.trans hi) hi hj) h hx

private theorem location {N} {s : List (Finset (Fin N))} {x} (hx : x ∈ unionSlots s) :
    ∃ (i : ℕ) (hi : i < s.length), x ∈ s[i] := by
  obtain ⟨A,hA,hx⟩ := (union_mem _ _).mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨i,hi,hx⟩


set_option maxHeartbeats 2000000 in
theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hm : 0 < m) (F U R : List (Finset (Fin N)))
    (hf : IsFullSchedule p m Finset.univ (F++U.reverse++R)) (i j : ℕ) (ij : i<j) (ub : j ≤ U.length+1)
    (W : Finset (Fin N)) (old : IsFullSchedule (fun x y => p y x) m W ((U.drop i).take (j-1-i)))
    (s : List (Finset (Fin N))) (hs : IsFullSchedule p m W s) :
    let L := F++(U.drop (j-1)).reverse
    let T := (U.take i).reverse++R
    let σ := L++s++T
    let τ := localTime σ
    let a := L.length
    let b := a+s.length+1
    IsFullSchedule p m Finset.univ σ ∧
      a=F.length+U.length+1-j ∧ b=F.length+U.length+1-i ∧
      (∀ x, x∈W ↔ a<τ x ∧ τ x<b) ∧
      (∀ x∈W, τ x = a+localTime s x) ∧
      (∀ x, x∉W → τ x=localTime (F++U.reverse++R) x) ∧
      L.getLast? = (if j=U.length+1 then F.getLast? else U[j-1]?) ∧
      T.head? = (if i=0 then R.head? else U[i-1]?) := by
  classical
  let L := F++(U.drop (j-1)).reverse
  let T := (U.take i).reverse++R
  let M := ((U.drop i).take (j-1-i)).reverse
  let σ := L++s++T
  let oldS := L++M++T
  have cut : U.take i ++ (U.drop i).take (j-1-i) ++ U.drop (j-1) = U := by
    rw [List.append_assoc];conv_lhs => rhs;arg 2;rw [← show i+(j-1-i)=j-1 by omega,← List.drop_drop]
    simp
  have eq : oldS = F++U.reverse++R := by
    have e := congrArg List.reverse cut;simp only [List.reverse_append] at e
    simp only [oldS,L,M,T,List.append_assoc] at *
    rw [←e,List.append_assoc,List.append_assoc]
  have oldWhole : IsFullSchedule p m Finset.univ oldS := eq ▸ hf
  have mid : IsFullSchedule p m W M := reverse_full old
  have whole : IsFullSchedule p m Finset.univ σ := replace_middle_block m p Finset.univ W L M T s oldWhole mid.2.2.1 hs
  have lens : s.length=M.length := Nat.eq_of_mul_eq_mul_left hm ((full_count hs).symm.trans (full_count mid))
  have ml : M.length=j-1-i := by simp [M];omega
  have la : L.length=F.length+U.length+1-j := by simp [L];omega
  have lb : L.length+s.length+1=F.length+U.length+1-i := by omega
  have ind (l b r : List (Finset (Fin N))) (dis : (l++b++r).Pairwise Disjoint) (x : Fin N) (h : x∈unionSlots b) : localTime (l++b++r) x=l.length+localTime b x := by
    obtain ⟨k,hk,hx⟩ := location h
    have hi : l.length+k<(l++b).length := by simp;omega
    have hi' : l.length+k<(l++b++r).length := by simp;omega
    have mem : x∈(l++b++r)[l.length+k] := by simpa only [List.getElem_append_left hi,List.getElem_append_right (show l.length≤l.length+k by omega),Nat.add_sub_cancel_left] using hx
    rw [slot_time dis hi' mem,slot_time (List.pairwise_append.mp (List.pairwise_append.mp dis).1).2.1 hk hx];omega
  have domain : unionSlots s=W := hs.2.2.1
  have inside (x) (hx : x ∈ W) : localTime σ x=L.length+localTime s x := ind L s T whole.2.1 x (domain ▸ hx)
  have oldTime (x i) (hi : i<oldS.length) (hx : x∈oldS[i]) : localTime (F++U.reverse++R) x=i+1 := by rw [←eq];exact slot_time oldWhole.2.1 hi hx
  have all (x : Fin N) := location (s := σ) (x := x) (by rw [show unionSlots σ=Finset.univ from whole.2.2.1];simp)
  refine ⟨whole,la,lb,?_,inside,?_,?_,?_⟩
  · intro x;change x∈W ↔ L.length < localTime σ x ∧ localTime σ x < L.length+s.length+1;constructor
    · intro hx;rw [inside x hx];obtain ⟨k,hk,xk⟩ := location (domain ▸ hx);rw [slot_time hs.2.1 hk xk];omega
    · rintro ⟨al,bu⟩;obtain ⟨k,hk,xk⟩ := all x
      have e : localTime σ x=k+1 := slot_time whole.2.1 hk xk
      change L.length<localTime σ x at al;change localTime σ x<L.length+s.length+1 at bu
      have kl : k<(L++s).length := by simp only [List.length_append];omega
      have ku : k-L.length<s.length := by omega
      apply domain ▸ (union_mem _ _).mpr ?_;refine ⟨_,List.getElem_mem ku,?_⟩
      simpa only [σ,List.getElem_append_left kl,List.getElem_append_right (show L.length ≤ k by omega)] using xk
  · intro x no;obtain ⟨k,hk,xk⟩ := all x
    change localTime σ x = _;rw [slot_time whole.2.1 hk xk]
    have ko : k<oldS.length := by simpa only [oldS,σ,List.length_append,lens] using hk
    apply Eq.symm;apply oldTime x k ko
    by_cases a : k<L.length
    · have h1 : k<(L++s).length := by simp;omega
      have h2 : k<(L++M).length := by simp;omega
      simpa only [σ,oldS,List.getElem_append_left h1,List.getElem_append_left h2,List.getElem_append_left a] using xk
    · by_cases b : k<(L++s).length
      · have sz : k-L.length<s.length := by simp only [List.length_append] at b;omega
        exact (no (domain ▸ (union_mem _ _).mpr ⟨_,List.getElem_mem sz,by simpa only [σ,List.getElem_append_left b,List.getElem_append_right (Nat.le_of_not_gt a)] using xk⟩)).elim
      · have hd : (L++s).length=(L++M).length := by simp [lens]
        simpa only [σ,oldS,List.getElem_append_right (Nat.le_of_not_gt b),List.getElem_append_right (show (L++M).length ≤ k by omega),hd] using xk
  · by_cases endp : j=U.length+1
    · simp [L,endp]
    · have ji : j-1<U.length := by omega
      simp [L,endp,List.getElem?_eq_getElem ji]
  · by_cases left : i=0
    · simp [T,left]
    · have ii : i ≤ U.length := by omega
      have il : i-1<U.length := by omega
      simp [T,left,List.getLast?_eq_getElem?,List.getElem?_take,ii,List.getElem?_eq_getElem il]

