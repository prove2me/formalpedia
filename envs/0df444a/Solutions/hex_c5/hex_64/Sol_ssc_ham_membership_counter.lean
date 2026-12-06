-- Prove2me | solution 1 for ssc_ham_membership_counter
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:24.301239+00:00
-- url     : https://prove2.me/submissions/5db8ed92-f86f-40c0-8b0f-454784e15ee7

import Definitions.hex_a8.hex_b5.Def_SscHamSearchWord
import Theorems.hex_af.hex_79.Thm_ssc_tm_counter_enumeration
open Ssc Ssc.HamCuts

private theorem decodeBits (w z : ℕ) (small : z<2^w) :
    Ssc.bitsValue ((List.finRange w).map (fun i=>z.testBit i.val))=z := by
  induction w generalizing z with
  | zero =>
    have : z=0 := by simpa using small
    simp [this,Ssc.bitsValue]
  | succ w ih =>
    have half : z/2<2^w := by rw [pow_succ] at small; omega
    rw [List.finRange_succ,List.map_cons,List.map_map]
    change (if z.testBit 0 then 1 else 0)+2*Ssc.bitsValue ((List.finRange w).map (fun i=>z.testBit (i.val+1)))=z
    simp only [Nat.testBit_succ,ih _ half,Nat.testBit_zero,decide_eq_true_eq]
    split <;> omega

private theorem fits (b : ℕ) : b<2^(b.log2+1) := by
  by_cases z : b=0
  · subst b; decide
  · by_contra! h
    have bad := (Nat.le_log2 z).mpr h
    omega

private theorem decodeFields (w : ℕ) (vals : List ℕ) (fits : ∀ v∈vals,v<2^w) (rest : List Bool) :
    readFields w vals.length (packedFields w vals++rest)=(vals,rest) := by
  induction vals with
  | nil => rfl
  | cons v xs ih =>
    have size : (bitField w v).length=w := by simp [bitField]
    have splitTake : (bitField w v ++ (packedFields w xs++rest)).take w=bitField w v := by
      calc
        _ = (bitField w v ++ (packedFields w xs++rest)).take (bitField w v).length :=
          congrArg (fun n => (bitField w v ++ (packedFields w xs++rest)).take n) size.symm
        _ = _ := by simp
    have splitDrop : (bitField w v ++ (packedFields w xs++rest)).drop w=packedFields w xs++rest := by
      calc
        _ = (bitField w v ++ (packedFields w xs++rest)).drop (bitField w v).length :=
          congrArg (fun n => (bitField w v ++ (packedFields w xs++rest)).drop n) size.symm
        _ = _ := by simp
    have valid : ∀ z∈xs,z<2^w := fun z hz=>fits z (List.mem_cons_of_mem _ hz)
    simp only [List.length_cons,packedFields,List.flatMap_cons,List.append_assoc,readFields]
    change (bitsValue ((bitField w v++(packedFields w xs++rest)).take w)::
      (readFields w xs.length ((bitField w v++(packedFields w xs++rest)).drop w)).1,
      (readFields w xs.length ((bitField w v++(packedFields w xs++rest)).drop w)).2)=_
    rw [splitTake,splitDrop,ih valid,show bitsValue (bitField w v)=v from decodeBits w v (fits v List.mem_cons_self)]

private theorem fieldSize (w : ℕ) (xs : List ℕ) : (packedFields w xs).length=xs.length*w := by
  induction xs with
  | nil => simp [packedFields]
  | cons v vs ih =>
    change (bitField w v++packedFields w vs).length=_
    simp [bitField,ih,Nat.succ_mul,Nat.add_comm]

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin m)) :
    let U := terminals src dst S
    let w := U.card*(n.log2+1)+S.card*(m.log2+1)
    w ≤ 2*S.card*(n.log2+1)+S.card*(m.log2+1) ∧
    (∀ (c : U→U) (T : Finset (Fin m)), T.card=S.card →
      let word := searchWord U c T
      let head := readFields (n.log2+1) U.card word
      head.1=colorValues U c ∧ readFields (m.log2+1) T.card head.2=(edgeValues T,[]) ∧
      ∃ t≤1+(3*w+4)*bitsValue word, after assignmentCounter (counterInput w) t=some (counterVisit word)) ∧
    (∃ t≤(3*w+4)*2^w+1, HaltsUsing assignmentCounter (counterInput w) (fun out=>out=[]) t (w+2)) := by
  let U := terminals src dst S
  let w := U.card*(n.log2+1)+S.card*(m.log2+1)
  have card : U.card≤2*S.card := by
    have h := Finset.card_union_le (S.image src) (S.image dst)
    have a := (Finset.card_image_le : (S.image src).card≤S.card)
    have b := (Finset.card_image_le : (S.image dst).card≤S.card)
    change (S.image src∪S.image dst).card≤_; omega
  obtain ⟨visit,halt⟩ := ssc_tm_counter_enumeration w
  refine ⟨Nat.add_le_add_right (Nat.mul_le_mul_right _ card) _,?_,halt⟩
  intro c T hT
  let a := colorValues U c
  let b := edgeValues T
  have alen : a.length=U.card := by simp [a,colorValues]
  have blen : b.length=T.card := by simp [b,edgeValues]
  have afit (x) (hx : x∈a) : x<2^(n.log2+1) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (c (U.orderIsoOfFin rfl i)).val.isLt.trans (fits n)
  have bfit (x) (hx : x∈b) : x<2^(m.log2+1) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact i.isLt.trans (fits m)
  have first := decodeFields (n.log2+1) a afit (packedFields (m.log2+1) b)
  have second := decodeFields (m.log2+1) b bfit []
  rw [alen] at first
  rw [blen,List.append_nil] at second
  have sz : (searchWord U c T).length=w := by
    change (packedFields (n.log2+1) a ++ packedFields (m.log2+1) b).length=_
    rw [List.length_append,fieldSize,fieldSize,alen,blen,hT]
  change readFields (n.log2+1) U.card (searchWord U c T)=(a,packedFields (m.log2+1) b) at first
  change (readFields (n.log2+1) U.card (searchWord U c T)).1=a ∧
    readFields (m.log2+1) T.card (readFields (n.log2+1) U.card (searchWord U c T)).2=(b,[]) ∧ _
  rw [first]
  exact ⟨rfl,second,visit _ sz⟩
