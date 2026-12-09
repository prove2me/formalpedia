-- Prove2me | solution 1 for DynApproxIdx.Main.native_local_edit_anchors
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:11:30.466381+00:00
-- url     : https://prove2.me/submissions/12d31f45-6699-4db2-b22c-9cca36a7594a

import Definitions.hex_ff.hex_f6.Def_DynApproxIdx_Main_LocalRunContext
import Theorems.hex_c1.hex_49.Thm_DynApproxIdx_Main_edit_run_anchor_or_shift
import Theorems.hex_c5.hex_79.Thm_DynApproxIdx_Main_native_pattern_split
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth

open DynApproxIdx.Main PMEdits.Main
private abbrev W := List ParseSymbol
private abbrev Ix := ℕ × ℕ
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

private abbrev vol (s : W) := (fragmentSpelling s).length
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

private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih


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

private theorem path_spelling (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (bound : n ≤ ops.length) :
    fragmentSpelling (L (lv+n))=fragmentSpelling (L lv) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    rfl
  | cons op ops ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have later := ih (lv+1) n path.2 (by simpa using bound)
      have step : fragmentSpelling (L (lv+1))=fragmentSpelling (L lv) := by rw [path.1,pass_spelling]
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using later.trans step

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

private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]


private theorem ends_count (s : W) : (layerRunEnds s).length=(parseRuns s).length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    rw [rows_length,layerRunEnds]
    by_cases q : xs.head?=some x <;> simp [q,ih]

private theorem raw_bounds (w : W) (p : ℕ) (valid : p<vol w) :
    vol (w.take (fragmentOwner w p)) ≤ p ∧ p < vol (w.take (fragmentOwner w p+1)) := by
  induction w generalizing p with
  | nil => simp at valid
  | cons x xs ih =>
    by_cases first : p<x.spell.length
    · simp [fragmentOwner,first]
    · have h : p-x.spell.length<vol xs := by rw [vc] at valid; omega
      have bounds := ih _ h
      rw [fragmentOwner,if_neg first]
      have form (i : ℕ) : (x::xs).take (1+i)=x::xs.take i := by rw [Nat.add_comm]; rfl
      rw [form,Nat.add_assoc,form,vc,vc]
      omega

private theorem cut_word {α : Type} (p w b : List α) (l n : ℕ) (h : l+n ≤ w.length) :
    ((p++w++b).drop (p.length+l)).take n=(w.drop l).take n := by
  rw [List.append_assoc,←List.drop_drop,List.drop_left,List.drop_append_of_le_length (by omega : l ≤ w.length)]
  exact List.take_append_of_le_length (by simp [List.length_drop]; omega)

private def wall (s : W) (i : ℕ) := vol (s.take i)
private theorem wall_mono (s : W) {i j : ℕ} (le : i ≤ j) : wall s i ≤ wall s j := by
  have h := List.take_add (l:=s) (i:=i) (j:=j-i)
  rw [show i+(j-i)=j by omega] at h
  simp only [wall,h,va,Nat.le_add_right]
private theorem frag_split (W : List ℕ) (i j k : ℕ) (lo : i ≤ j) (hi : j ≤ k) :
    frag W i k = frag W i j++frag W j k := by
  have eq := List.take_add (l:=W.drop i) (i:=j-i) (j:=k-j)
  simpa only [frag,show j-i+(k-j)=k-i by omega,List.drop_drop,show i+(j-i)=j by omega] using eq

private theorem change_inside (p : W) {a b : ℕ} (le : a ≤ b) (real : b<p.length) (diff : p[a]?≠p[b]?) :
    ∃ j, a ≤ j ∧ j<b ∧ j∈layerRunEnds p := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    exact False.elim (diff rfl)
  | succ b ih =>
    have step : a≤b := by
      by_contra h
      have same : a=b+1 := by omega
      exact diff (by rw [same])
    by_cases edge : p[b]?=p[b+1]?
    · exact (ih step (by omega) (fun d => diff (d.trans edge))).imp (fun j ⟨h1,h2,h3⟩ => ⟨h1,by omega,h3⟩)
    · exact ⟨b,step,by omega,(ends_spec _ _).mpr ⟨by omega,edge⟩⟩

private theorem changes_cover (P X A : List ℕ) (p t : W) (PS TS : Finset ℕ) (M : Finset Ix)
    (beta : ℕ) (positiveT : positive t) (positiveX : 0<X.length)
    (data : OrderedDominatingMarks P X A p t PS TS M beta) :
    let l:=fragmentOwner t A.length
    let r:=fragmentOwner t (A.length+(X.length-1))
    (tokenRunChanges t l r).card ≤ (parseRuns p).length+2*beta := by
  classical
  obtain ⟨_,_,tim,sound,sorted,_,uncovered⟩ := data
  let l:=fragmentOwner t A.length
  let r:=fragmentOwner t (A.length+(X.length-1))
  let H:=fragmentHat t A.length X.length
  let E:=tokenRunChanges t l r
  let D:=E.filter (fun j => j∈TS ∧ j+1∈TS)
  let Missing:=H \ TS
  have Hshape : H=Finset.Icc l r := hat_interval t positiveT _ _ positiveX
  have providers (i : ℕ) : ∃ z : Ix, i∈TS → z∈M ∧ fragmentOwner t (A.length+z.2)=i := by
    by_cases used : i∈TS
    · obtain ⟨z,zm,index⟩ := Finset.mem_image.mp (tim ▸ used)
      exact ⟨z,fun _ => ⟨zm,index⟩⟩
    · exact ⟨(0,0),fun m => False.elim (used m)⟩
  choose select sel using providers
  let ix:=fun i => fragmentOwner p (select i).1
  have eqLabel (i : ℕ) (im : i∈TS) : p[ix i]?=t[i]? := by
    obtain ⟨z,_,_,_,_,_,_,pmark,tmark,_,_,_⟩ := sound (select i) (sel i im).1
    rw [(sel i im).2] at tmark
    exact pmark.trans tmark.symm
  have monot {i j : ℕ} (im : i∈TS) (jm : j∈TS) (le : i ≤ j) : ix i ≤ ix j := by
    rcases le.eq_or_lt with rfl|lt
    · rfl
    · apply owner_mono
      by_contra h
      have move := sorted (select j) (sel j jm).1 (select i) (sel i im).1 (by omega)
      have back := owner_mono t (Nat.add_le_add_left move A.length)
      rw [(sel i im).2,(sel j jm).2] at back
      omega
  have grows (i : ℕ) (im : i∈D) : ∃ j, ix i ≤ j ∧ j < ix (i+1) ∧ j∈layerRunEnds p := by
    obtain ⟨em,mi,mj⟩ := Finset.mem_filter.mp im
    have struck := (ends_spec t i).mp (List.mem_toFinset.mp (Finset.mem_inter.mp em).1)
    have tag : p[ix i]?≠p[ix (i+1)]? := by rw [eqLabel i mi,eqLabel (i+1) mj];exact struck.2
    obtain ⟨sym,_,_,_,_,_,_,real,_,_,_,_⟩ := sound (select (i+1)) (sel (i+1) mj).1
    exact change_inside p (monot mi mj (by omega)) (List.getElem?_eq_some_iff.mp real).choose tag
  have chosen (i : ℕ) : ∃ j, i∈D → ix i ≤ j ∧ j < ix (i+1) ∧ j∈layerRunEnds p := by
    by_cases m : i∈D
    · exact (grows i m).imp (fun q h _ => h)
    · exact ⟨0,fun h => False.elim (m h)⟩
  choose key keyed using chosen
  have order (i j : ℕ) (im : i∈D) (jm : j∈D) (lt : i<j) : key i<key j := by
    have ai := (Finset.mem_filter.mp im).2.2
    have aj := (Finset.mem_filter.mp jm).2.1
    exact (keyed i im).2.1.trans_le ((monot ai aj lt).trans (keyed j jm).1)
  have inj : Set.InjOn key (D:Set ℕ) := by
    intro i im j jm eq
    rcases lt_trichotomy i j with l|r|g
    · exact False.elim ((Nat.ne_of_lt (order _ _ im jm l)) eq)
    · exact r
    · exact False.elim ((Nat.ne_of_lt (order _ _ jm im g)) eq.symm)
  have sub : D.image key ⊆ (layerRunEnds p).toFinset := by
    intro i im
    obtain ⟨j,jm,rfl⟩ := Finset.mem_image.mp im
    exact List.mem_toFinset.mpr (keyed j jm).2.2
  have dcap := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injOn inj,ends_count] at dcap
  have covered : E ⊆ D ∪ (Missing ∪ Missing.image (·-1)) := by
    intro i im
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp im).2
    have now : i∈H := Hshape ▸ Finset.mem_Icc.mpr ⟨lo,by omega⟩
    have next : i+1∈H := Hshape ▸ Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    by_cases used : i∈TS
    · by_cases used2 : i+1∈TS
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨im,used,used2⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i+1,Finset.mem_sdiff.mpr ⟨next,used2⟩,by simp⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨now,used⟩))))
  have cap := (Finset.card_le_card covered).trans (Finset.card_union_le ..)
  have um := Finset.card_union_le Missing (Missing.image (·-1))
  have sub2 := Finset.card_image_le (s:=Missing) (f:=fun a => a-1)
  change Missing.card ≤ beta at uncovered
  change E.card ≤ _
  omega

private theorem monotone_changes (s : W) {a b c d : ℕ} (ac : a≤c) (db : d≤b) :
    tokenRunChanges s c d ⊆ tokenRunChanges s a b := by
  intro i hi
  obtain ⟨edge,span⟩ := Finset.mem_inter.mp hi
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp span
  exact Finset.mem_inter.mpr ⟨edge,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩

private theorem left_limit (s : W) {l i radius : ℕ} (le : l ≤ i) (cap : (tokenRunChanges s l i).card ≤ radius) :
    localRunLeft s i radius ≤ l ∧ (tokenRunChanges s (localRunLeft s i radius) i).card ≤ radius := by
  let U:=(Finset.Icc 0 i).filter (fun j => (tokenRunChanges s j i).card ≤ radius)
  have present : l∈U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le⟩,cap⟩
  have used := Finset.min'_mem U ⟨l,present⟩
  exact ⟨Finset.min'_le U _ present,(Finset.mem_filter.mp used).2⟩
private theorem right_limit (s : W) {r i radius : ℕ} (le : i ≤ r) (valid : r<s.length)
    (cap : (tokenRunChanges s i r).card ≤ radius) :
    r ≤ localRunRight s i radius ∧ (tokenRunChanges s i (localRunRight s i radius)).card ≤ radius := by
  let U:=(Finset.Icc i (max i (s.length-1))).filter (fun j => (tokenRunChanges s i j).card ≤ radius)
  have present : r∈U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le,by omega⟩,cap⟩
  have used := Finset.max'_mem U ⟨r,present⟩
  exact ⟨Finset.le_max' U _ present,(Finset.mem_filter.mp used).2⟩

private theorem local_words (A X B : List ℕ) (s : W) (i q R : ℕ)
    (spelled : fragmentSpelling s=A++X++B) (positiveT : positive s) (non : 0<X.length)
    (inhat : i∈fragmentHat s A.length X.length)
    (mid : wall s (i+1)=A.length+q) (qfit : q ≤ X.length)
    (budget : (tokenRunChanges s (fragmentOwner s A.length) (fragmentOwner s (A.length+(X.length-1)))).card ≤ R) :
    (tokenRunChanges s (localRunLeft s i R) i).card ≤ R ∧
    (tokenRunChanges s i (localRunRight s i R)).card ≤ R ∧
    frag X 0 q <:+ (runAnchorWords s i R).1 ∧ frag X q X.length <+: (runAnchorWords s i R).2 := by
  let l:=fragmentOwner s A.length
  let r:=fragmentOwner s (A.length+(X.length-1))
  have span := Finset.mem_Icc.mp ((hat_interval s positiveT A.length X.length non) ▸ inhat)
  change l ≤ i ∧ i ≤ r at span
  have room : A.length+X.length ≤ vol s := by simp [vol,spelled]
  have first := raw_bounds s A.length (by omega)
  have last := raw_bounds s (A.length+(X.length-1)) (by omega)
  change wall s l ≤ A.length ∧ A.length<wall s (l+1) at first
  change wall s r ≤ A.length+(X.length-1) ∧ A.length+(X.length-1)<wall s (r+1) at last
  have okt : r<s.length := by
    by_contra h
    have e1 : s.take r=s := List.take_of_length_le (by omega)
    have e2 : s.take (r+1)=s := List.take_of_length_le (by omega)
    simp only [wall,e1,e2] at last
    omega
  obtain ⟨ll,lc⟩ := left_limit s span.1 ((Finset.card_le_card (monotone_changes s (a:=l) (c:=l) le_rfl span.2)).trans budget)
  obtain ⟨rr,rc⟩ := right_limit s span.2 okt ((Finset.card_le_card (monotone_changes s span.1 (b:=r) (d:=r) le_rfl)).trans budget)
  let a:=wall s (localRunLeft s i R)
  let b:=wall s (localRunRight s i R+1)
  let T:=A++X++B
  have aok : a ≤ A.length := (wall_mono s ll).trans first.1
  have bok : A.length+X.length ≤ b := by
    have h := wall_mono s (Nat.add_le_add_right rr 1)
    change _ ≤ b at h
    omega
  have actual (j h : ℕ) (low : j≤h) (hi : h≤X.length) :
      frag T (A.length+j) (A.length+h)=frag X j h := by
    change ((A++X++B).drop (A.length+j)).take (A.length+h-(A.length+j))=(X.drop j).take (h-j)
    rw [show A.length+h-(A.length+j)=h-j by omega,cut_word _ _ _ _ _ (by omega)]
  have left := frag_split T a A.length (A.length+q) aok (by omega)
  have right := frag_split T (A.length+q) (A.length+X.length) b (by omega) bok
  have bef := actual 0 q (by omega) qfit
  have aft := actual q X.length qfit le_rfl
  rw [Nat.add_zero] at bef
  rw [bef] at left
  rw [aft] at right
  refine ⟨lc,rc,?_,?_⟩
  · change frag X 0 q <:+ frag (fragmentSpelling s) a (wall s (i+1))
    rw [spelled,mid]
    exact ⟨frag T a A.length,left.symm⟩
  · change frag X q X.length <+: frag (fragmentSpelling s) (wall s (i+1)) b
    rw [spelled,mid]
    exact ⟨frag T (A.length+X.length) b,right.symm⟩

theorem solution (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) :
    let lam:=max 1 ops.length
    let slots:=5*k*lam
    let beta:=(slots+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=slots*(2*ops.length+1)+2*beta
    let f:=patternLevelOracle P ops
    ∃ (T : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      let out:=oRun balancedOracleProgram ω k P.length lam f T
      Halted balancedOracleProgram out.1 ∧ out.2 ≤ T ∧
      T ≤ 30+(4*k+10)*(lam+1)*(120+12*Nat.clog 2 P.length)+10*slots+8*lam+12 ∧
      out.1.output=(qs.flatMap fun q => [1,q.1,q.2])++[0,I.length]++(I.flatMap fun q => [q.1,q.2])++[v] ∧
      IsBMRDOutput k P.length f I v ∧ I.length ≤ slots ∧ v ≤ ops.length ∧
      (parseRuns (layer v)).length ≤ I.length*(2*ops.length+1) ∧
      (patternSplitNodes (layer v) alpha).card ≤ (slots*(2*ops.length+1)+1)*(2*alpha+1) ∧
      ∀ (X A B : List ℕ) (TL : ℕ → List ParseSymbol), ed P X ≤ k →
        CompressionPath TL 0 ops → TL 0=(A++X++B).map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        let p:=layer v
        let t:=TL v
        let text:=A++X++B
        (∃ (pi ti a b : ℕ) (sym : ParseSymbol),
          pi∈patternSplitNodes p alpha ∧ RunBoundaryAnchor t ti alpha ∧ p[pi]?=some sym ∧ t[ti]?=some sym ∧
          (fragmentSpelling (p.take (pi+1))).length=a ∧ (fragmentSpelling (t.take (ti+1))).length=A.length+b ∧
          0<a ∧ a ≤ P.length ∧ 0<b ∧ b ≤ X.length ∧ ed (frag P 0 a) (frag X 0 b)+ed (frag P a P.length) (frag X b X.length)=ed P X ∧
          (tokenRunChanges t (localRunLeft t ti reach) ti).card ≤ reach ∧
          (tokenRunChanges t ti (localRunRight t ti reach)).card ≤ reach ∧
          frag X 0 b <:+ (runAnchorWords t ti reach).1 ∧ frag X b X.length <+: (runAnchorWords t ti reach).2) ∨
        ∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          ed P (frag text start (start+X.length)) ≤ ed P X ∧ start∈Occ k P text := by
  let lam:=max 1 ops.length
  let slots:=5*k*lam
  let beta:=(slots+k)*(2*ops.length+1)+k
  let alpha:=beta+13*k+2
  let reach:=slots*(2*ops.length+1)+2*beta
  obtain ⟨T,qs,I,v,halt,time,steps,output,part,ni,vlim,runs,count,_⟩ :=
    native_pattern_split P k alpha ops layer hk hm path base finished w width ω
  refine ⟨T,qs,I,v,halt,time,steps,output,part,ni,vlim,runs,count,?_⟩
  intro X A B TL cost tp t0 tf
  change I.length ≤ slots at ni
  have monot := Nat.mul_le_mul_right (2*ops.length+1) (Nat.add_le_add ni cost)
  have oldcap : (I.length+ed P X)*(2*ops.length+1)+ed P X ≤ beta := by dsimp [beta];omega
  obtain ⟨J,U,_,_,_,_,_,_,_,marks,outcome⟩ :=
    edit_run_anchor_or_shift P X A B k v alpha I ops layer TL part hk cost path tp base t0 finished tf (by dsimp [alpha];omega)
  rcases outcome with anc|next
  · left
    obtain ⟨pi,ti,a,b,sym,_,tm,inP,inT,pTag,tTag,pE,tE,ap,af,bp,bf,cut⟩ := anc
    refine ⟨pi,ti,a,b,sym,inP,inT,pTag,tTag,pE,tE,ap,af,bp,bf,cut,?_⟩
    let t:=TL v
    have pos := positive_layer TL ops v (A++X++B) tp t0 vlim
    have density := changes_cover P X A (layer v) t _ _ _ _ pos (by omega) marks
    have m := Nat.mul_le_mul_right (2*ops.length+1) ni
    have cap : (tokenRunChanges t (fragmentOwner t A.length) (fragmentOwner t (A.length+(X.length-1)))).card ≤ reach := by
      dsimp only at density
      dsimp [reach];omega
    have markset := marks.2.2.1
    rw [markset] at tm
    obtain ⟨z,zm,index⟩ := Finset.mem_image.mp tm
    have good := marks.2.2.2.1 z zm
    obtain ⟨_,_,q,_,_,small,high,_,_,_,_,_⟩ := good
    have position : ti∈fragmentHat t A.length X.length := index ▸ Finset.mem_image.mpr ⟨z.2,Finset.mem_range.mpr (by omega),rfl⟩
    have spelled : fragmentSpelling t=A++X++B := by
      have h := path_spelling TL 0 v ops tp vlim
      rw [Nat.zero_add,t0] at h
      simpa [t,fragmentSpelling,List.flatMap_map,Function.comp_def,ParseSymbol.spell] using h
    exact local_words A X B t ti b reach spelled pos (by omega) position tE bf cap
  · exact Or.inr next
