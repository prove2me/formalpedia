-- Prove2me | solution 1 for DynApproxIdx.Main.edit_run_anchor_or_shift
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:05:02.49378+00:00
-- url     : https://prove2.me/submissions/91f78107-bd24-4a79-a495-3433e7a99ad0

import Theorems.hex_3a.hex_e4.Thm_DynApproxIdx_Main_nonuniform_hat_shift_or_nearby_defects
open DynApproxIdx.Main PMEdits.Main

private abbrev Ix := ℕ × ℕ
private abbrev W := List ParseSymbol
private abbrev vol (s : W) := (fragmentSpelling s).length

private def between (a b j : ℕ) := (a<j ∧ j<b) ∨ (b<j ∧ j<a)
private theorem pivot (M : Finset Ix) (non : M.Nonempty) (p t : Ix → ℕ) (pc tc : ℕ)
    (pm : ∀ a∈M,∀ b∈M,a.1 ≤ b.1 → p a ≤ p b)
    (tm : ∀ a∈M,∀ b∈M,a.1 ≤ b.1 → t a ≤ t b)
    (pdiff : ∀ a∈M,p a≠pc) :
    ∃ z∈M, (∀ a∈M, ¬between (p z) pc (p a)) ∧
      ∀ a∈M, between (t z) tc (t a) →
        (p a<pc ∧ tc<t a) ∨ (pc<p a ∧ t a<tc) := by
  let L:=M.filter (fun z => p z<pc)
  by_cases hasL : L.Nonempty
  · let K:=L.image Prod.fst
    obtain ⟨z,zl,ext⟩ := Finset.mem_image.mp (Finset.max'_mem K (hasL.image _))
    obtain ⟨zm,zp⟩ := Finset.mem_filter.mp zl
    have largest (a : Ix) (am : a∈M) (al : p a<pc) : a.1 ≤ z.1 := by
      rw [ext]; exact Finset.le_max' K _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨am,al⟩,rfl⟩)
    refine ⟨z,zm,?_,?_⟩
    · intro a am gap
      rcases gap with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact (Nat.not_le_of_lt h1) (pm a am z zm (largest a am h2))
      · omega
    · intro a am gap
      rcases gap with ⟨left,right⟩|⟨left,right⟩
      · right
        refine ⟨?_,right⟩
        have hne := pdiff a am
        by_contra h
        have small : p a<pc := by omega
        have aleft := tm a am z zm (largest a am small)
        omega
      · left
        refine ⟨?_,left⟩
        have low : a.1 ≤ z.1 := by
          by_contra h
          have out := tm z zm a am (by omega)
          omega
        exact (pm a am z zm low).trans_lt zp
  · let K:=M.image Prod.fst
    obtain ⟨z,zm,ext⟩ := Finset.mem_image.mp (Finset.min'_mem K (non.image _))
    have noleft (a : Ix) (am : a∈M) : pc<p a := by
      have ne := pdiff a am
      by_contra h
      exact hasL ⟨a,Finset.mem_filter.mpr ⟨am,by omega⟩⟩
    have least (a : Ix) (am : a∈M) : z.1 ≤ a.1 := by
      rw [ext];exact Finset.min'_le K _ (Finset.mem_image.mpr ⟨a,am,rfl⟩)
    refine ⟨z,zm,?_,?_⟩
    · intro a am gap
      have q := noleft a am
      have r := pm z zm a am (least _ am)
      rcases gap with ⟨_,_⟩|⟨_,_⟩ <;> omega
    · intro a am gap
      have r := tm z zm a am (least _ am)
      rcases gap with ⟨_,h⟩|⟨_,_⟩
      · exact Or.inr ⟨noleft a am,h⟩
      · omega

private theorem packed (S : Finset ℕ) (f : ℕ → ℕ) (n b : ℕ) (pos : 0<n)
    (spacing : ∀ i∈S,∀ j∈S, i<j → f i+n ≤ f j)
    (span : ∀ i∈S,∀ j∈S, f j ≤ f i+b*n) : S.card ≤ b+1 := by
  classical
  by_cases non : S.Nonempty
  · let i0:=S.min' non
    have initial : i0∈S := Finset.min'_mem S non
    let base:=f i0
    let key:=fun i => (f i-base)/n
    have lb (i : ℕ) (m : i∈S) : base ≤ f i := by
      have le : i0 ≤ i := Finset.min'_le S _ m
      rcases le.eq_or_lt with eq|lt
      · exact eq ▸ le_rfl
      · have d := spacing i0 initial i m lt; change f i0 ≤ f i;omega
    have ltkey (i j : ℕ) (hi : i∈S) (hj : j∈S) (lt : i<j) : key i < key j := by
      have inc := spacing i hi j hj lt
      have ok := lb i hi
      have diff : (f i-base)+n ≤ f j-base := by omega
      have dl := Nat.div_le_div_right (c:=n) diff
      rw [Nat.add_div_right _ pos] at dl
      exact dl
    have inj : Set.InjOn key (S: Set ℕ) := by
      intro i mi j mj eq
      rcases lt_trichotomy i j with l|r|g
      · exact False.elim ((Nat.ne_of_lt (ltkey _ _ mi mj l)) eq)
      · exact r
      · exact False.elim ((Nat.ne_of_lt (ltkey _ _ mj mi g)) eq.symm)
    have sub : S.image key ⊆ Finset.range (b+1) := by
      intro j jj
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp jj
      apply Finset.mem_range.mpr
      change (f i-base)/n<b+1
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      have h := span i0 initial i im
      change f i ≤ base+b*n at h
      rw [Nat.add_mul,Nat.one_mul];omega
    have bound := Finset.card_le_card sub
    rwa [Finset.card_image_of_injOn inj,Finset.card_range] at bound
  · have eq : S=∅ := Finset.not_nonempty_iff_eq_empty.mp non
    simp [eq]

private def strictlyBetween (a b : ℕ) := Finset.Ioo (min a b) (max a b)
private theorem membetween {a b j : ℕ} : j∈strictlyBetween a b ↔ between a b j := by
  simp only [strictlyBetween,Finset.mem_Ioo,between];omega
private theorem interval_length {a b : ℕ} : (strictlyBetween a b).card=max a b-min a b-1 := by
  simp [strictlyBetween,Nat.card_Ioo]
private theorem interval_budget (H D : Finset ℕ) {a b lo hi beta c : ℕ} (form : H=Finset.Icc lo hi)
    (aH : a∈H) (bH : b∈H) (miss : (H \ D).card ≤ beta) (rest : ((strictlyBetween a b) ∩ D).card ≤ c) :
    a ≤ b+(beta+c+1) ∧ b ≤ a+(beta+c+1) := by
  let U:=strictlyBetween a b
  have inside : U ⊆ H := by
    intro i im
    have aa := Finset.mem_Icc.mp (form ▸ aH)
    have bb := Finset.mem_Icc.mp (form ▸ bH)
    rw [form]
    rcases membetween.mp im with ⟨l,r⟩|⟨l,r⟩ <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have contain : U ⊆ (H \ D) ∪ (U ∩ D) := by
    intro i im
    by_cases h : i∈D
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨im,h⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨inside im,h⟩))
  have card := (Finset.card_le_card contain).trans (Finset.card_union_le ..)
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp (form ▸ aH)
  change (strictlyBetween a b).card ≤ (H \ D).card+((strictlyBetween a b) ∩ D).card at card
  rw [interval_length] at card
  omega
private inductive EditCol where
  | del (x : ℕ)
  | ins (y : ℕ)
  | both (x y : ℕ)
  deriving DecidableEq

private abbrev Cols := List EditCol
private def firstLetters : EditCol → List ℕ
  | .del x | .both x _ => [x]
  | .ins _ => []
private def secondLetters : EditCol → List ℕ
  | .ins y | .both _ y => [y]
  | .del _ => []
private def matched : EditCol → Bool
  | .both x y => decide (x=y)
  | _ => false
private abbrev firstWord (l : Cols) := l.flatMap firstLetters
private abbrev secondWord (l : Cols) := l.flatMap secondLetters
private abbrev matchCount (l : Cols) := (l.filter matched).length
private abbrev edits (l : Cols) := (l.filter (fun c => !matched c)).length
private abbrev sameLetter (x : ℕ) := EditCol.both x x

private theorem score_snoc (a b : Cols) : edits (a++b) = edits a + edits b := by simp [edits]
private theorem match_snoc (a b : Cols) : matchCount (a++b) = matchCount a + matchCount b := by simp [matchCount]
private theorem column_bounds (l : Cols) :
    matchCount l ≤ (firstWord l).length ∧ (firstWord l).length ≤ matchCount l + edits l ∧
      (secondWord l).length ≤ matchCount l + edits l := by
  induction l with
  | nil => simp [matchCount,edits]
  | cons c l ih =>
    cases c with
    | del x | ins x =>
      simp [firstWord,secondWord,firstLetters,secondLetters,matched,matchCount,edits] at *; omega
    | both x y =>
      by_cases h : x=y <;>
        simp [firstWord,secondWord,firstLetters,secondLetters,matched,matchCount,edits,h] at * <;> omega

private def reads (f : ℤ → ℕ) (u : ℤ) : List ℕ → Prop
  | [] => True
  | x::xs => f u=x ∧ reads f (u+1) xs

private theorem reads_spec (f : ℤ → ℕ) (u : ℤ) (xs : List ℕ) :
    reads f u xs ↔ ∀ i : ℕ, ∀ h : i<xs.length, f (u+i)=xs[i] := by
  induction xs generalizing u with
  | nil => simp [reads]
  | cons x xs ih =>
    rw [reads,ih]
    constructor
    · rintro ⟨h,hs⟩ i hi
      cases i with
      | zero => simpa using h
      | succ i => simpa [add_assoc,add_comm,add_left_comm] using hs i (by simpa using hi)
    · intro H
      refine ⟨by simpa using (show f (u+((0:ℕ):ℤ))=x from H 0 (by simp)),?_⟩
      intro i hi
      simpa [add_assoc,add_comm,add_left_comm] using (show f (u+((i+1:ℕ):ℤ))=xs[i] from H (i+1) (by simpa using hi))

private theorem reads_chars (s : List ℕ) : reads (chars s) 0 s := by
  apply (reads_spec ..).mpr
  intro i hi
  simp [chars, List.getD_eq_getElem?_getD,hi]

private theorem word_unique (f : ℤ → ℕ) (x y : List ℕ) (h : x.length=y.length)
    (hx : reads f 0 x) (hy : reads f 0 y) : x=y := by
  apply List.ext_getElem h
  intro i h1 h2
  exact ((reads_spec ..).mp hx i h1).symm.trans ((reads_spec ..).mp hy i h2)

private theorem prepend_step (f g : ℤ → ℕ) (a b z : ℤ × ℤ) (A : List (ℤ × ℤ))
    (h : IsAlignment b.1 z.1 b.2 z.2 A) (hs : IsStep a b) :
    IsAlignment a.1 z.1 a.2 z.2 (a::A) ∧
      alnCost f g (a::A) = stepCost f g a b + alnCost f g A := by
  obtain ⟨hh,ht,hc⟩ := h
  cases A with
  | nil => simp at hh
  | cons c cs =>
    have he : c=b := by simpa using hh
    subst c
    exact ⟨⟨rfl,by simpa using ht,List.isChain_cons_cons.mpr ⟨hs,hc⟩⟩,rfl⟩

private theorem from_columns (f g : ℤ → ℕ) (l : Cols) (u v : ℤ)
    (hu : reads f u (firstWord l)) (hv : reads g v (secondWord l)) :
    ∃ A, IsAlignment u (u+(firstWord l).length) v (v+(secondWord l).length) A ∧ alnCost f g A = edits l := by
  induction l generalizing u v with
  | nil => exact ⟨[(u,v)],by simp [IsAlignment],rfl⟩
  | cons c l ih =>
    cases c with
    | del x =>
      obtain ⟨A,hA,hc⟩ := ih (u+1) v hu.2 hv
      have hh := prepend_step f g (u,v) (u+1,v) (u+1+(firstWord l).length,v+(secondWord l).length) A hA (Or.inl rfl)
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; simp [stepCost,matched,edits,Nat.add_comm]
    | ins y =>
      obtain ⟨A,hA,hc⟩ := ih u (v+1) hu hv.2
      have hh := prepend_step f g (u,v) (u,v+1) (u+(firstWord l).length,v+1+(secondWord l).length) A hA (Or.inr (Or.inl rfl))
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; simp [stepCost,matched,edits,Nat.add_comm]
    | both x y =>
      obtain ⟨A,hA,hc⟩ := ih (u+1) (v+1) hu.2 hv.2
      have hh := prepend_step f g (u,v) (u+1,v+1)
        (u+1+(firstWord l).length,v+1+(secondWord l).length) A hA (Or.inr (Or.inr rfl))
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; by_cases h : x=y <;> simp [stepCost,hu.1,hv.1,matched,edits,h,Nat.add_comm]

private theorem to_columns (f g : ℤ → ℕ) (a : ℤ × ℤ) (as : List (ℤ × ℤ)) (z : ℤ × ℤ)
    (last : (a::as).getLast? = some z) (hc : (a::as).IsChain IsStep) :
    ∃ l : Cols, reads f a.1 (firstWord l) ∧ reads g a.2 (secondWord l) ∧
      a.1+(firstWord l).length=z.1 ∧ a.2+(secondWord l).length=z.2 ∧
      edits l = alnCost f g (a::as) := by
  induction as generalizing a with
  | nil =>
    have he : a=z := by simpa using last
    subst z
    exact ⟨[],trivial,trivial,by simp [firstWord],by simp [secondWord],rfl⟩
  | cons b bs ih =>
    obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨l,hf,hg,hl,hr,hcost⟩ := ih b (by simpa using last) hc
    have Hcost : alnCost f g (a::b::bs) = stepCost f g a b + alnCost f g (b::bs) := rfl
    rcases hs with rfl | rfl | rfl
    · refine ⟨.del (f a.1)::l,⟨rfl,hf⟩,hg,?_,hr,?_⟩
      · simpa [firstWord,firstLetters,add_assoc,add_comm,add_left_comm] using hl
      · rw [Hcost,←hcost]; simp [edits,matched,stepCost,Nat.add_comm]
    · refine ⟨.ins (g a.2)::l,hf,⟨rfl,hg⟩,hl,?_,?_⟩
      · simpa [secondWord,secondLetters,add_assoc,add_comm,add_left_comm] using hr
      · rw [Hcost,←hcost]; simp [edits,matched,stepCost,Nat.add_comm]
    · refine ⟨.both (f a.1) (g a.2)::l,⟨rfl,hf⟩,⟨rfl,hg⟩,?_,?_,?_⟩
      · simpa [firstWord,firstLetters,add_assoc,add_comm,add_left_comm] using hl
      · simpa [secondWord,secondLetters,add_assoc,add_comm,add_left_comm] using hr
      · rw [Hcost,←hcost]; by_cases h : f a.1=g a.2 <;> simp [edits,matched,stepCost,h,Nat.add_comm]

private theorem col_path (l : Cols) :
    ∃ A, IsAlignment 0 (firstWord l).length 0 (secondWord l).length A ∧
      alnCost (chars (firstWord l)) (chars (secondWord l)) A = edits l := by
  simpa using from_columns _ _ l 0 0 (reads_chars _) (reads_chars _)

private theorem ed_le_cols (l : Cols) : ed (firstWord l) (secondWord l) ≤ edits l :=
  Nat.sInf_le (col_path l)

private theorem optimal_cols (P X : List ℕ) :
    ∃ l : Cols, firstWord l = P ∧ secondWord l = X ∧ edits l = ed P X := by
  let d : Cols := (P.map EditCol.del) ++ X.map EditCol.ins
  have hd : firstWord d = P ∧ secondWord d = X := by
    constructor <;> simp [d,firstWord,secondWord,List.flatMap_map,firstLetters,secondLetters]
  have hnon : Set.Nonempty {c | ∃ A, IsAlignment 0 P.length 0 X.length A ∧ alnCost (chars P) (chars X) A = c} :=
    ⟨edits d,by change ∃ A, IsAlignment 0 P.length 0 X.length A ∧ _; simpa only [hd.1,hd.2] using col_path d⟩
  obtain ⟨A,h,hcost⟩ := Nat.sInf_mem hnon
  obtain ⟨hh,hl,hch⟩ := h
  cases A with
  | nil => simp at hh
  | cons a as =>
    have he : a=(0,0) := by simpa using hh
    subst a
    obtain ⟨l,hf,hg,hp,hx,hc⟩ := to_columns (chars P) (chars X) (0,0) as (P.length,X.length) hl hch
    have hpl : (firstWord l).length=P.length := by change (0:ℤ)+↑(firstWord l).length=↑P.length at hp; omega
    have hxl : (secondWord l).length=X.length := by change (0:ℤ)+↑(secondWord l).length=↑X.length at hx; omega
    exact ⟨l,word_unique _ _ _ hpl hf (reads_chars P),word_unique _ _ _ hxl hg (reads_chars X),hc.trans hcost⟩



private theorem word_delta (P X : List ℕ) : P.length ≤ X.length+ed P X ∧ X.length ≤ P.length+ed P X := by
  obtain ⟨l,p,x,c⟩ := optimal_cols P X
  have d (w : Cols) : (firstWord w).length ≤ (secondWord w).length+edits w ∧
      (secondWord w).length ≤ (firstWord w).length+edits w := by
    induction w with
    | nil => simp [edits]
    | cons h t ih =>
      cases h with
      | del y | ins y => simp [firstWord,secondWord,firstLetters,secondLetters,edits,matched] at *;omega
      | both u v => by_cases same : u=v <;> simp [firstWord,secondWord,firstLetters,secondLetters,edits,matched,same] at * <;> omega
  simpa only [p,x,c] using d l
private theorem vals (s : W) (p : ParseSymbol × ℕ) (hp : p∈parseRuns s) :
    0 < p.2 ∧ p.1∈s := by
  induction s with
  | nil => simp [parseRuns] at hp
  | cons x xs ih =>
    cases eq : parseRuns xs with
    | nil =>
      have ep : p=(x,1) := by simpa [parseRuns,eq] using hp
      simp [ep]
    | cons h tail =>
      obtain ⟨y,n⟩ := h
      by_cases xy : x=y
      · simp only [parseRuns,eq,if_pos xy,List.mem_cons] at hp
        rcases hp with rfl | m
        · simp
        · have e := ih (by simp [eq,m])
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩
      · simp only [parseRuns,eq,if_neg xy] at hp
        rcases List.mem_cons.mp hp with rfl | prev
        · simp
        · have e := ih (by simpa [eq] using prev)
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩

private def positive (s : W) := ∀ x∈s, 0 < x.spell.length

private theorem keep_positive (op : FragmentPass) (s : W) (all : positive s) : positive (op.apply s) := by
  cases op with
  | runs =>
    intro x h
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
    have e := vals _ _ mem
    simpa [ParseSymbol.spell] using Nat.mul_pos e.1 (all _ e.2)
  | half L =>
    induction s using halfLevel.induct L with
    | case1 => exact all
    | case2 x => exact all
    | case3 x y xs hit ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_pos hit]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · have ht := all x (by simp)
        simpa [ParseSymbol.spell] using Nat.add_pos_left ht y.spell.length
      · apply ih _ z rest
        intro z hz; apply all z; simp [hz]
    | case4 x y xs miss ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_neg miss]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact all _ (by simp)
      · apply ih _ z rest
        intro z hz; exact all _ (List.mem_cons_of_mem _ hz)

private theorem layer_pos (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (base : positive (L lv)) (bound : n ≤ ops.length) :
    positive (L (lv+n)) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    exact base
  | cons op ops ih =>
    cases n with
    | zero => exact base
    | succ n =>
      have atNext : positive (L (lv+1)) := by rw [path.1]; exact keep_positive _ _ base
      have out := ih (lv+1) n path.2 atNext (by simp at bound;omega)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out

private theorem ends_spec (s : W) (i : ℕ) :
    i∈layerRunEnds s ↔ i < s.length ∧ s[i]?≠s[i+1]? := by
  induction s generalizing i with
  | nil => simp [layerRunEnds]
  | cons x xs ih =>
    have zero : 0∉(layerRunEnds xs).map (1+·) := by simp
    cases i with
    | zero =>
      by_cases q : xs.head?=some x
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?]
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?,Ne.symm q]
    | succ i =>
      have mem : i+1∈(layerRunEnds xs).map (1+·) ↔ i∈layerRunEnds xs := by
        constructor
        · intro h
          obtain ⟨t,tin,eq⟩ := List.mem_map.mp h
          have et : t=i := by omega
          exact et ▸ tin
        · intro h; exact List.mem_map.mpr ⟨i,h,by omega⟩
      by_cases q : xs.head?=some x <;> simp [layerRunEnds,q,mem,ih]

private theorem splits_spec (s : W) (radius i : ℕ) : i∈patternSplitNodes s radius ↔ i < s.length ∧
    ∃ e, (e=0 ∨ e<s.length ∧ s[e]?≠s[e+1]?) ∧ e ≤ i+radius ∧ i ≤ e+radius := by
  simp only [patternSplitNodes,Finset.mem_biUnion,Finset.mem_insert,List.mem_toFinset,ends_spec,
    Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨e,he,⟨low,high⟩,lt⟩
    exact ⟨lt,e,he,by omega,high⟩
  · rintro ⟨lt,e,he,lo,hi⟩
    exact ⟨e,he,⟨by omega,hi⟩,lt⟩


@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by simp [vol,fragmentSpelling]

private theorem positive_layer (L : ℕ → W) (ops : List FragmentPass) (v : ℕ) (p : List ℕ)
    (h : CompressionPath L 0 ops) (base : L 0=p.map ParseSymbol.letter) (reach : v ≤ ops.length) :
    positive (L v) := by
  have h0 : positive (L 0) := by
    intro x hx; rw [base] at hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ 0
  simpa using layer_pos L 0 v ops h h0 reach

private theorem owner_mono (s : W) {a b : ℕ} (h : a ≤ b) : fragmentOwner s a ≤ fragmentOwner s b := by
  induction s generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    by_cases small : a<x.spell.length
    · simp [fragmentOwner,small]
    · have large : ¬b<x.spell.length := by omega
      simpa [fragmentOwner,small,large] using ih (Nat.sub_le_sub_right h x.spell.length)

private theorem owner_zero (s : W) (pos : positive s) : fragmentOwner s 0=0 := by
  cases s with
  | nil => rfl
  | cons x xs => simp only [fragmentOwner,if_pos (pos _ List.mem_cons_self)]

private theorem owner_unit (s : W) (pos : positive s) (a : ℕ) :
    fragmentOwner s (a+1) ≤ fragmentOwner s a+1 := by
  induction s generalizing a with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have rest : positive xs := fun y m => pos y (List.mem_cons_of_mem _ m)
    by_cases low : a<x.spell.length
    · by_cases inside : a+1<x.spell.length
      · simp [fragmentOwner,low,inside]
      · have endpos : a+1-x.spell.length=0 := by omega
        simp [fragmentOwner,low,inside,endpos,owner_zero xs rest]
    · have beyond : ¬a+1<x.spell.length := by omega
      have next : a+1-x.spell.length=(a-x.spell.length)+1 := by omega
      have step := ih rest (a-x.spell.length)
      simp only [fragmentOwner,if_neg low,if_neg beyond,next]
      omega

private theorem intermediate_owner (s : W) (pos : positive s) (a b k : ℕ) (ab : a ≤ b)
    (lo : fragmentOwner s a ≤ k) (hi : k ≤ fragmentOwner s b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ fragmentOwner s t=k := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    exact ⟨0,le_rfl,le_rfl,le_antisymm lo hi⟩
  | succ b ih =>
    by_cases eq : a=b+1
    · exact ⟨a,le_rfl,ab,le_antisymm lo (eq.symm ▸ hi)⟩
    by_cases top : k ≤ fragmentOwner s b
    · obtain ⟨t,ta,tb,found⟩ := ih (by omega) top
      exact ⟨t,ta,by omega,found⟩
    · have jump := owner_unit s pos b
      exact ⟨b+1,ab,le_rfl,by omega⟩

private theorem hat_interval (s : W) (pos : positive s) (base n : ℕ) (non : 0<n) :
    fragmentHat s base n=Finset.Icc (fragmentOwner s base) (fragmentOwner s (base+(n-1))) := by
  ext i
  simp only [fragmentHat,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨owner_mono s (by omega),owner_mono s (by omega)⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨t,tlo,thi,eq⟩ := intermediate_owner s pos base (base+(n-1)) i (by omega) lo hi
    have rel : base+(t-base)=t := by omega
    exact ⟨t-base,by omega,by simpa only [rel] using eq⟩

private theorem right_band (s : W) (i radius : ℕ) (x : ParseSymbol) (hit : s[i]?=some x) (no : ¬NearRunEnd s i radius) :
    ∀ d ≤ radius+1, s[i+d]?=some x := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro bound
    cases d with
    | zero => simpa using hit
    | succ d =>
      have prev := ih d (by omega) (by omega)
      by_contra changed
      apply no
      have inside : i+d<s.length := (List.getElem?_eq_some_iff.mp prev).choose
      refine ⟨i+d,by omega,by omega,(ends_spec _ _).mpr ⟨inside,?_⟩,?_⟩
      · rw [prev]; intro e; apply changed; simpa only [Nat.add_assoc] using e.symm
      · intro t lo hi
        rw [hit]; have atT := ih (t-i) (by omega) (by omega)
        rwa [show i+(t-i)=t by omega] at atT

private theorem left_band (s : W) (i radius : ℕ) (x : ParseSymbol) (hit : s[i]?=some x) (no : ¬NearRunStart s i radius) :
    ∀ d ≤ radius+1, d ≤ i ∧ s[i-d]?=some x := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro bound
    cases d with
    | zero => simp [hit]
    | succ d =>
      obtain ⟨di,prev⟩ := ih d (by omega) (by omega)
      have span (z : ℕ) (lo : i-d ≤ z) (hi : z ≤ i) : s[z]?=s[i]? := by
        rw [hit]; have hh := (ih (i-z) (by omega) (by omega)).2
        rwa [show i-(i-z)=z by omega] at hh
      have neq : s[i-d]?≠none := by rw [prev]; exact Option.some_ne_none _
      have more : d+1 ≤ i := by
        by_contra! h
        exact no ⟨i-d,by omega,by omega,neq,Or.inl (by omega),span⟩
      refine ⟨more,?_⟩
      by_contra changed
      apply no
      refine ⟨i-d,by omega,by omega,neq,Or.inr ?_,span⟩
      rw [prev,show i-d-1=i-(d+1) by omega]
      exact changed

private theorem buffer (s : W) (i radius : ℕ) (x : ParseSymbol) (hit : s[i]?=some x)
    (no : ¬ RunBoundaryAnchor s i radius) (z : ℕ) (left : i ≤ z+(radius+1)) (right : z ≤ i+(radius+1)) : s[z]?=some x := by
  by_cases order : i ≤ z
  · have eq := right_band s i radius x hit (fun m => no (Or.inr m)) (z-i) (by omega)
    rwa [show i+(z-i)=z by omega] at eq
  · have eq := (left_band s i radius x hit (fun m => no (Or.inl m)) (i-z) (by omega)).2
    rwa [show i-(i-z)=z by omega] at eq

private theorem owner_at (p b : W) (x : ParseSymbol) (t : ℕ) (low : vol p ≤ t)
    (high : t < vol p+x.spell.length) : fragmentOwner (p++x::b) t=p.length := by
  induction p generalizing t with
  | nil => simpa [fragmentOwner] using high
  | cons y ys ih =>
    simp only [vc] at low high
    rw [List.cons_append,fragmentOwner,if_neg (by omega)]
    rw [ih _ (by omega) (by omega)]
    simp [Nat.add_comm]

private theorem larger_candidate {s : W} {i a b : ℕ} (h : i∈patternSplitNodes s a) (ab : a ≤ b) : i∈patternSplitNodes s b := by
  obtain ⟨bound,e,edge,left,right⟩ := (splits_spec _ _ _).mp h
  exact (splits_spec _ _ _).mpr ⟨bound,e,edge,by omega,by omega⟩

private def wall (s : W) (i : ℕ) := vol (s.take i)
private theorem wall_mono (s : W) {i j : ℕ} (le : i ≤ j) : wall s i ≤ wall s j := by
  have h := List.take_add (l:=s) (i:=i) (j:=j-i)
  rw [show i+(j-i)=j by omega] at h
  simp only [wall,h,va,Nat.le_add_right]
private theorem wall_next (s : W) (i : ℕ) (x : ParseSymbol) (hit : s[i]?=some x) :
    wall s (i+1)=wall s i+x.spell.length := by
  rw [wall,wall,List.take_add_one,hit];simp
private theorem site (pre post : W) (x : ParseSymbol) :
    wall (pre++x::post) pre.length=vol pre ∧
      wall (pre++x::post) (pre.length+1)=vol pre+x.spell.length := by
  have h : (pre++x::post)[pre.length]?=some x := by simp
  have f : wall (pre++x::post) pre.length=vol pre := by simp [wall]
  exact ⟨f,by rw [wall_next _ _ _ h,f]⟩
private theorem node_spacing {s : W} {i j : ℕ} {x : ParseSymbol} (lt : i<j) (hit : s[j]?=some x) :
    wall s (i+1)+x.spell.length ≤ wall s (j+1) := by
  rw [wall_next s _ _ hit];exact Nat.add_le_add_right (wall_mono s lt) _
private theorem factor_bound (F : List (List ℕ)) (i : ℕ) : endPos F i ≤ F.flatten.length := by
  have h := congrArg (fun t : List (List ℕ) => (t.map List.length).sum) (List.take_append_drop (i+1) F)
  simp only [List.map_append,List.sum_append] at h
  change ((F.take (i+1)).map List.length).sum ≤ F.flatten.length
  rw [List.length_flatten,←h];omega
private theorem read_hat (s : W) (base n d : ℕ) (ok : d<n) : fragmentOwner s (base+d)∈fragmentHat s base n :=
  Finset.mem_image.mpr ⟨d,Finset.mem_range.mpr ok,rfl⟩

private theorem mark_drift (P X A : List ℕ) (p t : W) (k : ℕ) (budget : ed P X ≤ k)
    (z : Ix) (m : AlignedMarkEnds P X A p t z) :
    let pi:=fragmentOwner p z.1
    let ti:=fragmentOwner t (A.length+z.2)
    A.length+wall p (pi+1) ≤ wall t (ti+1)+k ∧ wall t (ti+1) ≤ A.length+wall p (pi+1)+k := by
  obtain ⟨x,a,b,_,pa,_,qb,_,_,pend,tend,split⟩ := m
  have d := word_delta (frag P 0 a) (frag X 0 b)
  simp [frag,Nat.min_eq_left pa,Nat.min_eq_left qb] at d
  have pref : ed (P.take a) (X.take b) ≤ k := by
    have h : ed (frag P 0 a) (frag X 0 b) ≤ k := by omega
    simpa [frag] using h
  change wall p (_+1)=a at pend
  change wall t (_+1)=A.length+b at tend
  dsimp only
  rw [pend,tend];omega
private theorem candidate_of_anchor (s : W) (i a : ℕ) (valid : i<s.length) (anc : RunBoundaryAnchor s i a) :
    i∈patternSplitNodes s (a+1) := by
  apply (splits_spec _ _ _).mpr
  rcases anc with ⟨e,ei,ie,_,edge,_⟩|⟨e,ie,ei,edge,_⟩
  · rcases edge with rfl|different
    · exact ⟨valid,0,Or.inl rfl,by omega,by omega⟩
    · by_cases zero : e=0
      · exact ⟨valid,0,Or.inl rfl,by omega,by omega⟩
      · exact ⟨valid,e-1,Or.inr ⟨by omega,by rwa [show e-1+1=e by omega]⟩,by omega,by omega⟩
  · exact ⟨valid,e,Or.inr ((ends_spec _ _).mp edge),by omega,by omega⟩

private theorem nearby_split (P X A : List ℕ) (p t : W) (PS TS : Finset ℕ) (M : Finset Ix)
    (x : ParseSymbol) (beta k alpha : ℕ) (hk : ed P X ≤ k) (radius : beta+13*k+2 ≤ alpha)
    (ppos : positive p) (tpos : positive t) (px : 0<x.spell.length)
    (pu : ∀ i∈PS,p[i]?=some x) (tu : ∀ i∈TS,t[i]?=some x)
    (cert : OrderedDominatingMarks P X A p t PS TS M beta) (bad : NearbyParseDefects P X A p t x k) :
    StiffenerRunSplit P X A p t PS TS alpha := by
  obtain ⟨non,pimg,timg,sound,sorted,unP,unT⟩ := cert
  obtain ⟨Q,a,Xs,Ps,f,g,pl,pr,tl,tr,py,ty,prim,apos,power,xdec,pdec,_,_,
    _,_,_,_,_,_,pshape,tshape,pdiff,tdiff,_,_,ploc,pend,tloc,tend,zeta,z1,z2,z3,z4⟩ := bad
  let pc:=pl.length
  let tc:=tl.length
  let pi:=fun z : Ix => fragmentOwner p z.1
  let ti:=fun z : Ix => fragmentOwner t (A.length+z.2)
  have pd (z : Ix) (zm : z∈M) : pi z∈PS := pimg ▸ Finset.mem_image.mpr ⟨z,zm,rfl⟩
  have td (z : Ix) (zm : z∈M) : ti z∈TS := timg ▸ Finset.mem_image.mpr ⟨z,zm,rfl⟩
  have monotP (a : Ix) (_ : a∈M) (b : Ix) (_ : b∈M) (ab : a.1 ≤ b.1) : pi a ≤ pi b := owner_mono p ab
  have monotT (a : Ix) (am : a∈M) (b : Ix) (bm : b∈M) (ab : a.1 ≤ b.1) : ti a ≤ ti b :=
    owner_mono t (Nat.add_le_add_left (sorted a am b bm ab) _)
  have ptag : p[pc]?=some py := by rw [pshape];simp [pc]
  have ttag : t[tc]?=some ty := by rw [tshape];simp [tc]
  have pNE (z : Ix) (zm : z∈M) : pi z≠pc := by
    intro eq
    have same := pu _ (pd z zm)
    rw [eq,ptag] at same
    exact pdiff (Option.some.inj same)
  obtain ⟨z,zm,pempty,cross⟩ := pivot M non pi ti pc tc monotP monotT pNE
  have pw := site pl pr py
  have tw := site tl tr ty
  change wall (pl++py::pr) pc=vol pl ∧ wall (pl++py::pr) (pc+1)=vol pl+py.spell.length at pw
  change wall (tl++ty::tr) tc=vol tl ∧ wall (tl++ty::tr) (tc+1)=vol tl+ty.spell.length at tw
  rw [←pshape] at pw
  rw [←tshape] at tw
  change startPos Ps g=vol pl at ploc
  change endPos Ps g=vol pl+py.spell.length at pend
  change A.length+startPos Xs f=vol tl at tloc
  change A.length+endPos Xs f=vol tl+ty.spell.length at tend
  have pWall := pw.1.trans ploc.symm
  have pEnd := pw.2.trans pend.symm
  have tWall := tw.1.trans tloc.symm
  have tEnd := tw.2.trans tend.symm
  have ppy : 0<py.spell.length := ppos py (by rw [pshape];simp)
  have tty : 0<ty.spell.length := tpos ty (by rw [tshape];simp)
  have pbnd := factor_bound Ps g
  have tbnd := factor_bound Xs f
  rw [pdec.2.1] at pbnd
  rw [xdec.2.1] at tbnd
  have pcFit : startPos Ps g<P.length := by omega
  have tcFit : startPos Xs f<X.length := by omega
  have pHat : pc∈fragmentHat p 0 P.length := by
    have inside := read_hat p 0 P.length (startPos Ps g) pcFit
    rw [Nat.zero_add,pshape,owner_at pl pr py _ (by omega) (by omega)] at inside
    rwa [←pshape] at inside
  have tHat : tc∈fragmentHat t A.length X.length := by
    have inside := read_hat t A.length X.length (startPos Xs f) tcFit
    rw [tshape,owner_at tl tr ty _ (by omega) (by omega)] at inside
    rwa [←tshape] at inside
  obtain ⟨sym,e,h,zp,ep,zt,et,pz,tz,pendz,tendz,split⟩ := sound z zm
  have zpHat : pi z∈fragmentHat p 0 P.length := by simpa [pi] using read_hat p 0 P.length z.1 (by omega)
  have ztHat : ti z∈fragmentHat t A.length X.length := read_hat t A.length X.length z.2 (by omega)
  have empty : strictlyBetween (pi z) pc ∩ PS=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hit
    obtain ⟨between,tag⟩ := Finset.mem_inter.mp hit
    rw [pimg] at tag
    obtain ⟨aa,am,rfl⟩ := Finset.mem_image.mp tag
    exact pempty aa am (membetween.mp between)
  have pclose := interval_budget (fragmentHat p 0 P.length) PS (c:=0) (hat_interval p ppos 0 P.length (by omega)) zpHat pHat unP (by rw [empty];rfl)
  let S:=strictlyBetween (ti z) tc ∩ TS
  have area (i : ℕ) (im : i∈S) :
      if ti z ≤ tc then
        A.length+endPos Ps g ≤ wall t (i+1)+k ∧ wall t (i+1) ≤ A.length+startPos Xs f
      else
        A.length+endPos Xs f ≤ wall t (i+1) ∧ wall t (i+1) ≤ A.length+startPos Ps g+k := by
    obtain ⟨isBetween,tag⟩ := Finset.mem_inter.mp im
    have range := membetween.mp isBetween
    rw [timg] at tag
    obtain ⟨b,bm,rfl⟩ := Finset.mem_image.mp tag
    have drift := mark_drift P X A p t k hk b (sound b bm)
    change A.length+wall p (pi b+1) ≤ wall t (ti b+1)+k ∧ wall t (ti b+1) ≤ A.length+wall p (pi b+1)+k at drift
    have crossing := cross b bm range
    change between (ti z) tc (ti b) at range
    unfold between at range
    by_cases dir : ti z ≤ tc
    · rw [if_pos dir]
      have side : pc<pi b ∧ ti b<tc := by rcases range with ⟨_,_⟩|⟨_,_⟩ <;> rcases crossing with ⟨_,_⟩|⟨_,_⟩ <;> omega
      have pp := wall_mono p (show pc+1 ≤ pi b+1 by omega)
      have tt := wall_mono t (show ti b+1 ≤ tc by omega)
      change A.length+endPos Ps g ≤ wall t (ti b+1)+k ∧ wall t (ti b+1) ≤ A.length+startPos Xs f
      omega
    · rw [if_neg dir]
      have side : pi b<pc ∧ tc<ti b := by rcases range with ⟨_,_⟩|⟨_,_⟩ <;> rcases crossing with ⟨_,_⟩|⟨_,_⟩ <;> omega
      have pp := wall_mono p (show pi b+1 ≤ pc by omega)
      have tt := wall_mono t (show tc+1 ≤ ti b+1 by omega)
      change A.length+endPos Xs f ≤ wall t (ti b+1) ∧ wall t (ti b+1) ≤ A.length+startPos Ps g+k
      omega
  have nearL : startPos Xs f ≤ endPos Ps g+12*(k*Q.length) := by omega
  have nearR : startPos Ps g ≤ endPos Xs f+12*(k*Q.length) := by omega
  have qsize : Q.length ≤ x.spell.length := by rw [power];simp only [qpow,List.length_flatten,List.map_replicate,List.sum_replicate_nat];simpa using Nat.mul_le_mul_right Q.length apos
  have kq := Nat.mul_le_mul_left k qsize
  have unit : k ≤ k*x.spell.length := by simpa using Nat.mul_le_mul_left k px
  have scale : 12*(k*Q.length)+k ≤ (13*k)*x.spell.length := by
    calc
      _ ≤ 12*(k*x.spell.length)+k*x.spell.length := Nat.add_le_add (Nat.mul_le_mul_left 12 kq) unit
      _ = _ := by ring
  have crosses : S.card ≤ 13*k+1 := by
    apply packed S (fun i => wall t (i+1)) x.spell.length (13*k) px
    · intro i im j jm ij
      exact node_spacing ij (tu j (Finset.mem_inter.mp jm).2)
    · intro i im j jm
      have a1 := area i im
      have a2 := area j jm
      by_cases dir : ti z ≤ tc
      · rw [if_pos dir] at a1 a2
        omega
      · rw [if_neg dir] at a1 a2
        omega
  have tclose := interval_budget (fragmentHat t A.length X.length) TS (hat_interval t tpos A.length X.length (by omega)) ztHat tHat unT crosses
  have panc : RunBoundaryAnchor p (pi z) beta := by
    by_contra no
    have same := buffer p (pi z) beta x (pu _ (pd z zm)) no pc (by omega) (by omega)
    rw [ptag] at same
    exact pdiff (Option.some.inj same)
  have tanc : RunBoundaryAnchor t (ti z) alpha := by
    by_contra no
    have same := buffer t (ti z) alpha x (tu _ (td z zm)) no tc (by omega) (by omega)
    rw [ttag] at same
    exact tdiff (Option.some.inj same)
  have iok : pi z<p.length := (List.getElem?_eq_some_iff.mp (pu _ (pd z zm))).choose
  exact ⟨pi z,ti z,e,h,sym,pd z zm,td z zm,larger_candidate (candidate_of_anchor p _ _ iok panc) (by omega),
    tanc,pz,tz,pendz,tendz,by omega,ep,by omega,et,split⟩
private theorem depth_le (w : W) (ops : List FragmentPass) : fragmentLevel w ops ≤ ops.length := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    rw [fragmentLevel]
    split
    · exact Nat.zero_le _
    · have r := ih (retainedFragment op w); simp; omega



theorem solution (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X+13*k+2 ≤ alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let p:=PL v
      let t:=TL v
      let PS:=alignedDominants P ops p v 0 J
      let TS:=alignedDominants X ops t v A.length T
      let text:=A++X++B
      OrderedDominatingMarks P X A p t PS TS (alignedStiffenerMarks P ops v J T) ((I.length+ed P X)*(2*ops.length+1)+ed P X) ∧
      (StiffenerRunSplit P X A p t PS TS alpha ∨
        ∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          ed P (frag text start (start+X.length)) ≤ ed P X ∧ start∈Occ k P text) := by
  obtain ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,res⟩ :=
    nonuniform_hat_shift_or_nearby_defects P X A B k v alpha I ops PL TL part hk cost pp tp p0 t0 pf tf (by omega) (by omega)
  refine ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,?_⟩
  rcases res with ans|found|⟨x,positiveX,_,pu,tu,_,_,_,bad⟩
  · exact Or.inl ans
  · exact Or.inr found
  · have boundv : v ≤ ops.length := by
      have h := part.2.2.1 0 (by omega)
      rw [←h];exact depth_le _ _
    exact Or.inl (nearby_split P X A (PL v) (TL v) _ _ _ x _ k alpha cost radius
      (positive_layer PL ops v P pp p0 boundv) (positive_layer TL ops v (A++X++B) tp t0 boundv) positiveX pu tu marks bad)
