-- Prove2me | solution 1 for FixedMachinePrec.normalized_switch_pair_marks
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T07:55:10.452722+00:00
-- url     : https://prove2.me/submissions/3abe2186-4d6e-4140-bdf5-e43e43df9b58

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

import Theorems.hex_29.hex_ba.Thm_FixedMachinePrec_switch_block_priority_cutoffs
import Theorems.hex_55.hex_8f.Thm_FixedMachinePrec_walk_between_priority_prefixes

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

private theorem normalized_exists {N} (p : Fin N → Fin N → Prop) (m : ℕ) (U : Finset (Fin N)) (pri : List (Fin N))
    (hm : 3 ≤ m) (hf : ∃ S, IsFullSchedule p m U S) : ∃ S, IsNormalized p m U pri S := by
  classical
  let enum := ((Finset.range (U.card+1)).biUnion fun n => (Finset.univ : Finset (Fin n → Finset (Fin N))).image List.ofFn).filter (IsFullSchedule p m U)
  have mem (S) (hs : IsFullSchedule p m U S) : S ∈ enum := by
    have h := full_count hs
    have hlen : S.length < U.card+1 := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S.length,Finset.mem_range.mpr hlen,Finset.mem_image.mpr ⟨S.get,Finset.mem_univ _,by simp⟩⟩,hs⟩
  obtain ⟨S,hs⟩ := hf
  obtain ⟨Z,hZ,hmin⟩ := Finset.exists_min_image enum (priEnc pri) ⟨S,mem S hs⟩
  exact ⟨Z,(Finset.mem_filter.mp hZ).2,fun T hT => hmin T (mem T hT)⟩


set_option maxHeartbeats 1600000 in
theorem solution {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W P G D : Finset (Fin N)) (h : ℕ) (hh : h ≤ N+1)
    (hpP : IsIdealIn p Finset.univ P) (upD : ∀ x ∈ D, ∀ y, p x y → y ∈ D)
    (birth : W \ D ⊆ G)  (ext : Finset (Fin N))
    (extUp : ∀ x ∈ ext, ∀ y ∈ W, p x y → y ∈ ext) (hf : ∃ S, IsFullSchedule p m W S) (hm : 3 ≤ m) (hn : W.Nonempty) :
    let Q := (G ∩ Atom.rankSuffixSet rank h) ∪ D
    (W ∩ Q ⊆ P) → (W \ Q ⊆ ext) →
    ∃ (A B C T : List (Fin N)) (S : List (Finset (Fin N))) (marks : List ℕ) (c : ℕ),
      let pri := A++B++C++T
      IsPriorityList p W pri ∧ IsNormalized p m W pri S ∧ (∀ l ∈ [A,B,C,T], l.Pairwise (fun x y => rank x < rank y)) ∧
      A.toFinset=(W ∩ P) \ Q ∧ B.toFinset=(W ∩ Q) \ D ∧ C.toFinset=W ∩ D ∧ T.toFinset=W \ P ∧
      (0::marks).Pairwise (· < ·) ∧ (0::marks).getLast?=some c ∧ c ∈ marks ∧ Separates p S (W∩P) c ∧
      let flat := fun (F : Finset (Fin N)) => ∃ t, 1 ≤ t ∧ t ≤ N+1 ∧ (F=D ∪ Atom.rankSuffixSet rank t ∨ F=D ∩ Atom.rankSuffixSet rank t)
      let sep := fun F z => if z=0 then (W ∩ (P \ F)) ⊆ ext else Separates p S (W ∩ (P \ F)) z
      (∀ z ∈ marks, 1 ≤ z ∧ z ≤ S.length ∧ ∃ F, flat F ∧ Separates p S (W ∩ (P \ F)) z) ∧
      (0::marks).IsChain (fun a b => ∃ F, flat F ∧ sep F a ∧ sep F b ∧
        ((∃ e ∈ S.getD (b-1) ∅, ∀ y ∈ W \ (W ∩ (P \ F)), ¬p y e) ∨ (a=0 ∧ b=c ∧ W ∩ (P \ F)=W ∩ P))) := by
  classical
  let Q := (G ∩ Atom.rankSuffixSet rank h) ∪ D
  dsimp only;intro cover exterior
  obtain ⟨A,B,C,T,hl,hA,hB,hC,hT,sort,beginning,ending,threshold⟩ := switch_block_priority_cutoffs p hp rank hr W P G D h hh hpP upD birth cover
  let pri := A++B++C++T
  let lo := A.length;let hi := A.length+B.length+C.length
  obtain ⟨S,norm⟩ := normalized_exists p m W pri hm hf
  have len : hi ≤ W.card := by
    have he : pri.length=W.card := by rw [← hl.2.1,List.toFinset_card_of_nodup hl.1]
    rw [←he];simp only [pri,List.length_append,hi];omega
  have init : priorityPrefix pri lo ⊆ ext := by rw [beginning];intro x hx;obtain ⟨wq,no⟩ := Finset.mem_sdiff.mp hx;exact exterior (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp wq).1,no⟩)
  obtain ⟨l,c,inc,last,mem,final,atMark,chain⟩ := walk_between_priority_prefixes p hp hm W hn pri hl S norm lo hi (by dsimp [lo,hi];omega) len ext extUp init
  let flat (F : Finset (Fin N)) := ∃ t, 1 ≤ t ∧ t ≤ N+1 ∧ (F=D ∪ Atom.rankSuffixSet rank t ∨ F=D ∩ Atom.rankSuffixSet rank t)
  have getFlat (j) (lb : lo ≤ j) (ub : j ≤ hi) : ∃ F, flat F ∧ priorityPrefix pri j=W∩(P \ F) := by
    obtain ⟨t,ht,hN,e|e⟩ := threshold j lb ub
    · exact ⟨_,⟨t,ht,hN,Or.inl rfl⟩,e.trans (by ext; simp;tauto)⟩
    · exact ⟨_,⟨t,ht,hN,Or.inr rfl⟩,e.trans (by ext; simp;tauto)⟩
  change priorityPrefix pri hi = W∩P at ending
  refine ⟨A,B,C,T,S,l,c,hl,norm,sort,hA,hB,hC,hT,inc,last,mem,ending ▸ final,?_,?_⟩
  · intro z hz;obtain ⟨pos,bound,k,lb,ub,sep⟩ := atMark z hz
    obtain ⟨F,hF,e⟩ := getFlat k lb ub;exact ⟨pos,bound,F,hF,e ▸ sep⟩
  · apply chain.imp;intro a b e
    obtain ⟨k,lb,ub,sa,sb,free⟩ := e
    obtain ⟨F,hF,eq⟩ := getFlat k lb ub
    refine ⟨F,hF,eq ▸ sa,eq ▸ sb,?_⟩
    rcases free with spare | ⟨a0,bc,khi⟩
    · exact Or.inl (eq ▸ spare)
    · exact Or.inr ⟨a0,bc,eq.symm.trans (khi ▸ ending)⟩
