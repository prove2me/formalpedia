-- Prove2me | solution 1 for DynApproxIdx.Main.greedy_prefix_edit_search
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:44:33.365825+00:00
-- url     : https://prove2.me/submissions/0b6c364a-9437-41d5-b090-777c677db0f6

import Definitions.hex_10.hex_fe.Def_DynApproxIdx_Main_GreedyPrefixEdits
open DynApproxIdx.Main.GreedyPrefix PMEdits.Main

private inductive Walk : List ℕ → List ℕ → ℕ → Prop
  | done {s k} : Walk [] s k
  | same {x p s k} : Walk p s k → Walk (x::p) (x::s) k
  | erase {x p s k} : Walk p s k → Walk (x::p) s (k+1)
  | insert {y p s k} : Walk p s k → Walk p (y::s) (k+1)
  | replace {x y p s k} : Walk p s k → Walk (x::p) (y::s) (k+1)

private theorem spare {p s : List ℕ} {k : ℕ} (h : Walk p s k) : Walk p s (k+1) := by
  induction h with
  | done => exact .done
  | same _ ih => exact .same ih
  | erase _ ih => exact .erase ih
  | insert _ ih => exact .insert ih
  | replace _ ih => exact .replace ih

private theorem drop_left {p s : List ℕ} {k : ℕ} (h : Walk p s k) :
    ∀ x ps, p=x::ps → Walk ps s (k+1) := by
  induction h with
  | done => simp
  | same h _ => rintro _ _ ⟨⟩; exact .insert h
  | erase h _ => rintro _ _ ⟨⟩; exact spare (spare h)
  | insert h ih => rintro x ps e; exact .insert (ih x ps e)
  | replace h _ => rintro _ _ ⟨⟩; exact spare (.insert h)

private theorem drop_right {p s : List ℕ} {k : ℕ} (h : Walk p s k) :
    ∀ y ss, s=y::ss → Walk p ss (k+1) := by
  induction h with
  | done => intros; exact .done
  | same h _ => rintro _ _ ⟨⟩; exact .erase h
  | erase h ih => rintro y ss e; exact .erase (ih y ss e)
  | insert h _ => rintro _ _ ⟨⟩; exact spare (spare h)
  | replace h _ => rintro _ _ ⟨⟩; exact spare (.erase h)

private theorem cancel (p s : List ℕ) (x k : ℕ) : Walk (x::p) (x::s) k ↔ Walk p s k := by
  constructor
  · intro h
    cases h with
    | same h => exact h
    | erase h => exact drop_right h _ _ rfl
    | insert h => exact drop_left h _ _ rfl
    | replace h => exact spare h
  · exact Walk.same

private theorem strip_spec (p s : List ℕ) (k : ℕ) :
    (Walk p s k ↔ Walk (strip p s).1 (strip p s).2 k) ∧
    ∀ x xs y ys, strip p s = (x::xs,y::ys) → x≠y := by
  induction p generalizing s with
  | nil => simp [strip]
  | cons x p ih =>
    cases s with
    | nil => simp [strip]
    | cons y s =>
      by_cases h : x=y
      · subst y
        simpa [strip,cancel] using ih s
      · simp [strip,h]; grind

private theorem report_spec (k : ℕ) (p s : List ℕ) :
    (0 < reports k p s ↔ Walk p s k) ∧ reports k p s ≤ 3^k ∧
      2*calls k p s + 1 ≤ 3^(k+1) := by
  induction k generalizing p s with
  | zero =>
    have ⟨can,mismatch⟩ := strip_spec p s 0
    rw [can]
    unfold reports calls
    rcases q : strip p s with ⟨u,v⟩
    cases u with
    | nil => simp;exact .done
    | cons x xs =>
      change (0 < 0 ↔ Walk (x::xs) v 0) ∧ 0 ≤ 1 ∧ 3 ≤ 3
      refine ⟨⟨by omega,?_⟩,by omega,by omega⟩
      intro h
      cases h with
      | same h => exact False.elim (mismatch _ _ _ _ q rfl)
  | succ k ih =>
    have ⟨can,mismatch⟩ := strip_spec p s (k+1)
    rw [can]
    unfold reports calls
    rcases q : strip p s with ⟨u,v⟩
    have pe : 0 < 3^k := by positivity
    cases u with
    | nil => simp only [Nat.zero_lt_one,true_iff,pow_succ];exact ⟨.done,by omega,by omega⟩
    | cons x xs =>
      cases v with
      | nil =>
        obtain ⟨h,a,c⟩ := ih xs []
        simp only [pow_succ] at *
        refine ⟨h.trans ⟨Walk.erase,?_⟩,by omega,by omega⟩
        intro w;cases w with | erase h => exact h
      | cons y ys =>
        have ne := mismatch x xs y ys q
        obtain ⟨h₁,a₁,c₁⟩ := ih xs (y::ys)
        obtain ⟨h₂,a₂,c₂⟩ := ih (x::xs) ys
        obtain ⟨h₃,a₃,c₃⟩ := ih xs ys
        simp only [pow_succ] at *
        refine ⟨⟨?_,?_⟩,by omega,by omega⟩
        · intro hits
          rcases (show 0<reports k xs (y::ys) ∨ 0<reports k (x::xs) ys ∨ 0<reports k xs ys by omega) with z|z|z
          · exact .erase (h₁.mp z)
          · exact .insert (h₂.mp z)
          · exact .replace (h₃.mp z)
        · intro w
          cases w with
          | same _ => contradiction
          | erase h => have := h₁.mpr h;omega
          | insert h => have := h₂.mpr h;omega
          | replace h => have := h₃.mpr h;omega

/-- A column records the actual symbols consumed by an alignment step. -/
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

private theorem cols_walk (cs : Cols) (suffix : List ℕ) (k : ℕ) (le : edits cs ≤ k) :
    Walk (firstWord cs) (secondWord cs ++ suffix) k := by
  induction cs generalizing k with
  | nil => exact .done
  | cons c cs ih =>
    cases c with
    | del x =>
      have h : edits cs+1 ≤ k := by simpa [edits,matched] using le
      obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      exact .erase (ih k' (by omega))
    | ins y =>
      have h : edits cs+1 ≤ k := by simpa [edits,matched] using le
      obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      exact .insert (ih k' (by omega))
    | both x y =>
      by_cases he : x=y
      · subst y
        exact .same (ih k (by simpa [edits,matched] using le))
      · have h : edits cs+1 ≤ k := by simpa [edits,matched,he] using le
        obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
        exact .replace (ih k' (by omega))

private theorem walk_cols {p s : List ℕ} {k : ℕ} (h : Walk p s k) :
    ∃ (cs : Cols) (suffix : List ℕ), firstWord cs=p ∧ secondWord cs ++ suffix=s ∧ edits cs ≤ k := by
  induction h with
  | done => exact ⟨[],_,rfl,rfl,Nat.zero_le _⟩
  | @same x p s k _ ih =>
    obtain ⟨cs,r,rfl,rfl,le⟩ := ih
    exact ⟨.both x x::cs,r,rfl,rfl,by simpa [edits,matched] using le⟩
  | @erase x p s k _ ih =>
    obtain ⟨cs,r,rfl,rfl,le⟩ := ih
    exact ⟨.del x::cs,r,rfl,rfl,by simpa [edits,matched] using Nat.succ_le_succ le⟩
  | @insert y p s k _ ih =>
    obtain ⟨cs,r,rfl,rfl,le⟩ := ih
    exact ⟨.ins y::cs,r,rfl,rfl,by simpa [edits,matched] using Nat.succ_le_succ le⟩
  | @replace x y p s k _ ih =>
    obtain ⟨cs,r,rfl,rfl,le⟩ := ih
    refine ⟨.both x y::cs,r,rfl,rfl,?_⟩
    by_cases h : x=y <;> simp [edits,matched,h] at * <;> omega

theorem solution (k : ℕ) (p s : List ℕ) :
    (0 < reports k p s ↔ ∃ t ≤ s.length, ed p (s.take t) ≤ k) ∧
    reports k p s ≤ 3^k ∧ 2*calls k p s + 1 ≤ 3^(k+1) := by
  obtain ⟨spec,bounds⟩ := report_spec k p s
  refine ⟨spec.trans ⟨?_,?_⟩,bounds⟩
  · intro w
    obtain ⟨cs,r,rfl,rfl,le⟩ := walk_cols w
    exact ⟨(secondWord cs).length,by simp,by simpa using (ed_le_cols cs).trans le⟩
  · rintro ⟨t,_,le⟩
    obtain ⟨cs,hp,ht,he⟩ := optimal_cols p (s.take t)
    have w := cols_walk cs (s.drop t) k (he ▸ le)
    simpa [hp,ht] using w
