-- Prove2me | solution 1 for DynApproxIdx.Main.distinct_dominating_symbols_split
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:30:39.040451+00:00
-- url     : https://prove2.me/submissions/10741c90-fac5-4ad9-a907-e03208055d97

import Definitions.hex_4e.hex_3b.Def_DynApproxIdx_Main_DominatingHat
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_monotone_fragment_levels
import Theorems.hex_ff.hex_a5.Thm_DynApproxIdx_Main_lemma_7_1

import Definitions.hex_94.hex_9a.Def_DynApproxIdx_Main_AlignedStiffenerMarks
import Theorems.hex_38.hex_21.Thm_DynApproxIdx_Main_synchronized_dominating_offsets

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private abbrev Ix := ℕ × ℕ
private theorem depth_le (w : W) (ops : List FragmentPass) : fragmentLevel w ops ≤ ops.length := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    rw [fragmentLevel]
    split
    · exact Nat.zero_le _
    · have r := ih (retainedFragment op w); simp; omega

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

private theorem right_edge (s : W) (i j : ℕ) (lt : i<j) (jin : j<s.length) (diff : s[i]?≠s[j]?) :
    NearRunEnd s i (j-i-1) := by
  classical
  let pred := fun z : ℕ => i ≤ z ∧ s[i]?≠s[z]?
  have any : ∃ z, pred z := ⟨j,lt.le,diff⟩
  let t := Nat.find any
  have atT : pred t := Nat.find_spec any
  have before : t ≤ j := Nat.find_min' any ⟨lt.le,diff⟩
  have grow : i<t := lt_of_le_of_ne atT.1 (fun e => atT.2 (by rw [e]))
  have same (z : ℕ) (lo : i ≤ z) (hi : z<t) : s[z]?=s[i]? := by
    by_contra miss
    exact Nat.find_min any hi ⟨lo,Ne.symm miss⟩
  let e := t-1
  have low : i ≤ e := by omega
  have high : e<t := by omega
  have ee : e+1=t := by omega
  refine ⟨e,low,by omega,(ends_spec s e).mpr ⟨by omega,?_⟩,fun z hz hz' => same _ hz (by omega)⟩
  rw [same _ low high,ee]
  exact atT.2

private theorem nearest_left (M : Finset Ix) (label : ℕ → Option ParseSymbol) (a b : Ix) (am : a∈M) (bm : b∈M)
    (lt : a.1<b.1) (diff : label a.1≠label b.1) :
    ∃ u∈M, ∃ v∈M, u.1<v.1 ∧ label u.1≠label v.1 ∧
      ∀ z∈M, z.1 ≤ u.1 ∨ v.1 ≤ z.1 := by
  classical
  let bad := fun j : ℕ => a.1<j ∧ ∃ q∈M, q.1=j ∧ label a.1≠label j
  have ex : ∃ n, bad n := ⟨b.1,lt,b,bm,rfl,diff⟩
  let j := Nat.find ex
  obtain ⟨aj,v,vm,ve,vbad⟩ := (show bad j from Nat.find_spec ex)
  let candidates := (M.filter (fun u => u.1<j)).image Prod.fst
  have key (z : Ix) (mem : z∈M) (less : z.1<j) : z.1∈candidates := Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨mem,less⟩,rfl⟩
  have non : candidates.Nonempty := ⟨_,key a am aj⟩
  let i := candidates.max' non
  have im : i∈candidates := Finset.max'_mem _ _
  obtain ⟨u,uh,ue⟩ := Finset.mem_image.mp im
  have um := (Finset.mem_filter.mp uh).1
  have uj := (Finset.mem_filter.mp uh).2
  have au : a.1 ≤ i := Finset.le_max' _ _ (key a am aj)
  have iSame : label a.1=label u.1 := by
    by_contra ne
    have lt' : a.1<u.1 := by
      by_contra! h
      have eq : a.1=u.1 := by omega
      exact ne (by rw [eq])
    exact Nat.find_min ex uj ⟨lt',u,um,rfl,ne⟩
  refine ⟨u,um,v,vm,by omega,?_,?_⟩
  · rwa [←iSame,ve]
  · intro z zm
    by_cases pre : z.1<j
    · have h := Finset.le_max' _ _ (key z zm pre)
      exact Or.inl (by change z.1 ≤ i at h; omega)
    · exact Or.inr (by omega)

private theorem nearby_in_hat (s : W) (pos : positive s) (base len : ℕ) (M : Finset ℕ) (a b : ℕ)
    (_aok : a<len) (bok : b<len) (ab : a<b)
    (diff : s[fragmentOwner s (base+a)]?≠s[fragmentOwner s (base+b)]?)
    (existsB : s[fragmentOwner s (base+b)]?≠none)
    (gap : ∀ i∈M, i ≤ fragmentOwner s (base+a) ∨ fragmentOwner s (base+b) ≤ i) :
    NearRunEnd s (fragmentOwner s (base+a)) ((fragmentHat s base len) \ M).card := by
  let p:=fragmentOwner s (base+a)
  let q:=fragmentOwner s (base+b)
  have order : p ≤ q := owner_mono s (Nat.add_le_add_left ab.le _)
  have lt : p<q := lt_of_le_of_ne order (fun e => diff (by change s[p]?=s[q]?; rw [e]))
  have qbound : q<s.length := by simpa [List.getElem?_eq_none_iff] using existsB
  have contained : Finset.Ioo p q ⊆ (fragmentHat s base len) \ M := by
    intro j hj
    obtain ⟨lj,hj'⟩ := Finset.mem_Ioo.mp hj
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · obtain ⟨t,ta,tb,eq⟩ := intermediate_owner s pos (base+a) (base+b) j (by omega) lj.le hj'.le
      have z : base+(t-base)=t := by omega
      exact Finset.mem_image.mpr ⟨t-base,Finset.mem_range.mpr (by omega),by simpa only [z] using eq⟩
    · intro marked
      have either := gap _ marked
      change j ≤ p ∨ q ≤ j at either
      omega
  have count : q-p-1 ≤ ((fragmentHat s base len) \ M).card := by
    simpa [Nat.card_Ioo,Nat.sub_sub] using Finset.card_le_card contained
  obtain ⟨e,elow,ecap,endpoint,const⟩ := right_edge s p q lt qbound diff
  exact ⟨e,elow,by omega,endpoint,const⟩

private theorem ordered_tail (p : Ix) (tail : List Ix) (sorted : IsSortedDisjoint (p::tail)) :
    ∀ q∈tail, p.2 ≤ q.1 := by
  induction tail generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨near,rest⟩ := List.isChain_cons_cons.mp sorted.2
    have ysrt : IsSortedDisjoint (y::ys) := ⟨fun z hz => sorted.1 z (List.mem_cons_of_mem _ hz),rest⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | mem
    · exact near
    · exact near.trans ((ysrt.1 y List.mem_cons_self).le.trans (ih y ysrt q mem))

private theorem block_order (J : List Ix) (sorted : IsSortedDisjoint J) (i j : ℕ) (ij : i<j) (hj : j<J.length) :
    (J.getD i (0,0)).2 ≤ (J.getD j (0,0)).1 := by
  induction J generalizing i j with
  | nil => simp at hj
  | cons a xs ih =>
    have st : IsSortedDisjoint xs := ⟨fun x hx => sorted.1 x (List.mem_cons_of_mem _ hx),sorted.2.tail⟩
    cases j with
    | zero => omega
    | succ j =>
      have inside : j<xs.length := by simpa using hj
      cases i with
      | zero =>
        change a.2 ≤ (xs.getD j (0,0)).1
        rw [List.getD_eq_getElem _ _ inside]
        exact ordered_tail a xs sorted _ (List.getElem_mem _)
      | succ i => exact ih st i j (by omega) inside

private theorem mark_iff (P : List ℕ) (ops : List FragmentPass) (v : ℕ) (J T : List Ix) (z : Ix) :
    z∈alignedStiffenerMarks P ops v J T ↔ ∃ i<J.length, ∃ d∈blockDominatingOffsets P ops v (J.getD i (0,0)),
       ((J.getD i (0,0)).1+d,(T.getD i (0,0)).1+d)=z := by
  simp [alignedStiffenerMarks]

private theorem actual_marks (P X A B : List ℕ) (v : ℕ) (ops : List FragmentPass)
    (PL TL : ℕ → W) (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops) (J T : List Ix)
    (len : J.length=T.length) (js : IsSortedDisjoint J) (ts : IsSortedDisjoint T)
    (jv : ∀ u∈J, u.2 ≤ P.length) (tv : ∀ t∈T, t.2 ≤ X.length)
    (align : ∀ (i : ℕ) (h : i<J.length) (h' : i<T.length),
      frag P J[i].1 J[i].2=frag X T[i].1 T[i].2 ∧
      ∀ q < ilen J[i], ed (frag P 0 (J[i].2-q)) (frag X 0 (T[i].2-q))+
        ed (frag P (J[i].2-q) P.length) (frag X (T[i].2-q) X.length)=ed P X) :
    let M := alignedStiffenerMarks P ops v J T
    alignedDominants P ops (PL v) v 0 J=M.image (fun z => fragmentOwner (PL v) z.1) ∧
    alignedDominants X ops (TL v) v A.length T=M.image (fun z => fragmentOwner (TL v) (A.length+z.2)) ∧
    (∀ z∈M, AlignedMarkEnds P X A (PL v) (TL v) z) ∧
    ∀ u∈M, ∀ t∈M, u.1 ≤ t.1 → u.2 ≤ t.2 := by
  let M := alignedStiffenerMarks P ops v J T
  let j := fun i : ℕ => J.getD i (0,0)
  let t := fun i : ℕ => T.getD i (0,0)
  let D := fun i : ℕ => blockDominatingOffsets P ops v (j i)
  have facts (i : ℕ) (hi : i<J.length) : (j i).2 ≤ P.length ∧ (t i).2 ≤ X.length ∧
      ilen (j i)=ilen (t i) ∧
      blockDominants P ops (PL v) v 0 (j i)=(D i).image (fun d => fragmentOwner (PL v) ((j i).1+d)) ∧
      blockDominants X ops (TL v) v A.length (t i)=(D i).image (fun d => fragmentOwner (TL v) (A.length+(t i).1+d)) ∧
      ∀ d∈D i, d< ilen (j i) ∧ AlignedMarkEnds P X A (PL v) (TL v) ((j i).1+d,(t i).1+d) := by
    have ti : i<T.length := by omega
    have jmem : j i∈J := by change J.getD i (0,0)∈J; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have tmem : t i∈T := by change T.getD i (0,0)∈T; rw [List.getD_eq_getElem _ _ ti]; exact List.getElem_mem _
    have copied := align i hi ti
    rw [←List.getD_eq_getElem J (0,0) hi,←List.getD_eq_getElem T (0,0) ti] at copied
    have rightP := jv _ jmem
    have rightT := tv _ tmem
    have dP := js.1 _ jmem
    have dT := ts.1 _ tmem
    have equal : ilen (j i)=ilen (t i) := by
      have words := congrArg List.length copied.1
      change (frag P (j i).1 (j i).2).length=(frag X (t i).1 (t i).2).length at words
      simp only [frag,List.length_take,List.length_drop] at words
      unfold ilen; omega
    obtain ⟨_,pe,te,all⟩ := synchronized_dominating_offsets P X A B (j i) (t i) v ops PL TL p0 t0 pp tp dP rightP dT rightT copied.1 copied.2
    refine ⟨rightP,rightT,equal,pe,te,?_⟩
    intro d dh
    obtain ⟨x,e,lt,cap,ps,ts',ep,et,cut⟩ := all d dh
    refine ⟨lt.trans_le cap,x,(j i).1+e,(t i).1+e,by simp; omega,?_,by simp; omega,?_,ps,?_,ep,?_,cut⟩
    · unfold ilen at cap; omega
    · rw [equal] at cap; unfold ilen at cap; omega
    · simpa only [Nat.add_assoc] using ts'
    · simpa only [Nat.add_assoc] using et
  have jmem (i : ℕ) (hi : i<J.length) : j i∈J := by
    change J.getD i (0,0)∈J; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have tmem (i : ℕ) (hi : i<J.length) : t i∈T := by
    change T.getD i (0,0)∈T; rw [List.getD_eq_getElem _ _ (by omega : i<T.length)]; exact List.getElem_mem _
  have project {L : List Ix} {z : ℕ → Ix} (lenL : L.length=J.length)
      (atI : ∀ i, ∀ h : i<J.length, z i=L[i]'(by omega)) (g : Ix → Finset ℕ) (F : Ix → ℕ)
      (each : ∀ i, i<J.length → g (z i)=(D i).image (fun d => F ((j i).1+d,(t i).1+d))) :
      L.toFinset.biUnion g=M.image F := by
    ext n
    simp only [Finset.mem_biUnion,List.mem_toFinset,Finset.mem_image]
    constructor
    · rintro ⟨u,um,gn⟩
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp um
      have inside : i<J.length := by omega
      have get : z i=u := (atI i inside).trans eq
      rw [←get,each i inside] at gn
      obtain ⟨d,dh,ans⟩ := Finset.mem_image.mp gn
      exact ⟨_,(mark_iff P ops v J T _).mpr ⟨i,inside,d,dh,rfl⟩,ans⟩
    · rintro ⟨q,qm,ans⟩
      obtain ⟨i,hi,d,dh,rfl⟩ := (mark_iff P ops v J T q).mp qm
      refine ⟨z i,atI i hi ▸ List.getElem_mem _,?_⟩
      rw [each _ hi]
      exact Finset.mem_image.mpr ⟨d,dh,ans⟩
  refine ⟨project (L:=J) (z:=j) rfl (fun i h => List.getD_eq_getElem _ _ h) _ _ (fun i h => (facts i h).2.2.2.1),
    project (L:=T) (z:=t) len.symm (fun i _ => List.getD_eq_getElem _ _ _) _ _ (fun i h => by simpa only [Nat.add_assoc] using (facts i h).2.2.2.2.1),?_,?_⟩
  · intro q marked
    obtain ⟨i,hi,d,dh,rfl⟩ := (mark_iff P ops v J T q).mp marked
    exact ((facts _ hi).2.2.2.2.2 d dh).2
  · intro u um q qm order
    obtain ⟨i,hi,d,dm,rfl⟩ := (mark_iff P ops v J T u).mp um
    obtain ⟨k,hk,h,hm,rfl⟩ := (mark_iff P ops v J T q).mp qm
    change (j i).1+d ≤ (j k).1+h at order
    change (t i).1+d ≤ (t k).1+h
    have dcap := ((facts _ hi).2.2.2.2.2 d dm).1
    have hcap := ((facts _ hk).2.2.2.2.2 h hm).1
    rcases lt_trichotomy i k with forward | eq | reverse
    · have barrier : (t i).2 ≤ (t k).1 := block_order T ts i k forward (by omega)
      rw [(facts i hi).2.2.1] at dcap; unfold ilen at dcap; omega
    · subst k; omega
    · have barrier : (j k).2 ≤ (j i).1 := block_order J js k i reverse hi
      unfold ilen at hcap; omega

namespace CoverageProof

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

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

private theorem stable_rows (p s : W) (h : boundary (· ≠ ·) p s) :
    parseRuns (p++s)=parseRuns p ++ parseRuns s := by
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases s with
      | nil => rfl
      | cons y ys =>
        obtain ⟨n,r,eq⟩ := rows_cons y ys
        have hn : x≠y := h x (by simp) y (by simp)
        change parseRuns (x::y::ys) = (x,1)::parseRuns (y::ys)
        rw [elem_rows x _ eq,if_neg hn,eq]
    | cons y ys =>
      have recEq := ih (shortened h)
      obtain ⟨n,r,eq⟩ := rows_cons y ys
      rw [eq] at recEq
      rw [List.cons_append,elem_rows x _ recEq,elem_rows x _ eq]
      by_cases hn : x=y <;> simp [hn]

private theorem stable_run (p s : W) (h : boundary (· ≠ ·) p s) :
    runLevel (p++s)=runLevel p ++ runLevel s := by simp [runLevel,stable_rows p s h]

private theorem initial_spec (x : ParseSymbol) (s : W) :
    s=List.replicate (takeInitial x s).1 x ++ (takeInitial x s).2 ∧
    ∀ y∈(takeInitial x s).2.head?, x≠y := by
  induction s with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · subst y
      simp only [takeInitial,if_true,List.replicate_succ,List.cons_append]
      exact ⟨congrArg (x::·) ih.1,ih.2⟩
    · simp [takeInitial,h]

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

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


private abbrev vol (s : W) := (fragmentSpelling s).length

@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by
  simp [vol,fragmentSpelling]
@[local simp] private theorem vp (x : ParseSymbol) (n : ℕ) : (ParseSymbol.power x n).spell.length=n*x.spell.length := by
  simp [ParseSymbol.spell]
@[local simp] private theorem vpair (x y : ParseSymbol) : (ParseSymbol.pair x y).spell.length=x.spell.length+y.spell.length := by simp [ParseSymbol.spell]
@[local simp] private theorem vrun (s : W) : vol (runLevel s)=vol s := congrArg List.length (pass_spelling .runs s)

private def InCell (s : W) (lo hi : ℕ) : Prop :=
  ∃ (p : W) (x : ParseSymbol) (q : W), s=p++x::q ∧ vol p ≤ lo ∧ hi ≤ vol p+x.spell.length

private theorem run_cell (a b : W) (x : ParseSymbol) (n : ℕ) :
    InCell (runLevel (a++List.replicate (n+1) x++b)) (vol a) (vol a+vol (List.replicate (n+1) x)) := by
  cases qa : takeInitial x a.reverse with
  | mk i pre =>
    cases qb : takeInitial x b with
    | mk j post =>
      have ha := initial_spec x a.reverse
      have hb := initial_spec x b
      rw [qa] at ha
      rw [qb] at hb
      have ae : a=pre.reverse++List.replicate i x := by simpa using congrArg List.reverse ha.1
      have be : b=List.replicate j x++post := hb.1
      let z := i+(n+1)+j
      have zp : 0 < z := by dsimp [z]; omega
      obtain ⟨k,ke⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt zp)
      have raw : a++List.replicate (n+1) x++b=pre.reverse++List.replicate z x++post := by
        have rel : a++List.replicate (n+1) x++b =
            pre.reverse++(List.replicate i x++List.replicate (n+1) x++List.replicate j x)++post := by
          rw [ae,be,List.append_assoc]; simp only [List.append_assoc]
        simpa [z] using rel
      have ls : boundary (· ≠ ·) pre.reverse (List.replicate z x++post) := by
        intro u hu v hv
        have hv' : x=v := by simpa [ke,List.replicate_succ] using hv
        exact hv' ▸ (ha.2 u (by simpa using hu)).symm
      have rs : boundary (· ≠ ·) (List.replicate z x) post := by
        intro u hu v hv
        have hu' : x=u := by simpa [ke,List.getLast?_replicate] using hu
        exact hu' ▸ hb.2 v hv
      have packed : runLevel (List.replicate z x)=[.power x z] := by simp [ke,runLevel,rep_rows]
      refine ⟨runLevel pre.reverse,.power x z,runLevel post,?_,?_,?_⟩
      · rw [raw,List.append_assoc,stable_run _ _ ls,stable_run _ _ rs,packed]
        rfl
      · simp only [ae,va,vr,vrun]; omega
      · simp only [ae,z,va,vr,vrun,vp,Nat.add_mul]; omega

private theorem push_cell (x : ParseSymbol) {s : W} {lo hi : ℕ} (h : InCell s lo hi) :
    InCell (x::s) (x.spell.length+lo) (x.spell.length+hi) := by
  obtain ⟨p,y,q,eq,low,high⟩ := h
  refine ⟨x::p,y,q,by simp [eq],by simp only [vc]; omega,by simp only [vc]; omega⟩

private theorem half_first (L : Finset ParseSymbol) (x : ParseSymbol) (b : W) :
    InCell (halfLevel L (x::b)) 0 x.spell.length := by
  cases b with
  | nil => exact ⟨[],x,[],rfl,le_rfl,by simp⟩
  | cons y ys =>
    by_cases hit : x∈L ∧ y∉L
    · exact ⟨[],.pair x y,halfLevel L ys,by rw [halfLevel,if_pos hit];rfl,le_rfl,by simp⟩
    · exact ⟨[],x,halfLevel L (y::ys),by rw [halfLevel,if_neg hit];rfl,le_rfl,by simp⟩

private theorem half_cell (L : Finset ParseSymbol) (a b : W) (x : ParseSymbol) :
    InCell (halfLevel L (a++x::b)) (vol a) (vol a+x.spell.length) := by
  induction a using halfLevel.induct L with
  | case1 => simpa using half_first L x b
  | case2 y =>
    by_cases hit : y∈L ∧ x∉L
    · refine ⟨[],.pair y x,halfLevel L b,?_,by simp,by simp⟩
      change halfLevel L (y::x::b)=_
      rw [halfLevel,if_pos hit]
      rfl
    · change InCell (halfLevel L (y::x::b)) _ _
      rw [halfLevel,if_neg hit]
      simpa using push_cell y (half_first L x b)
  | case3 y z ys hit ih =>
    rw [List.cons_append,List.cons_append,halfLevel,if_pos hit]
    simpa [Nat.add_assoc] using push_cell (.pair y z) ih
  | case4 y z ys miss ih =>
    rw [List.cons_append,List.cons_append,halfLevel,if_neg miss]
    simpa [Nat.add_assoc] using push_cell y ih

private theorem rising (op : FragmentPass) {s : W} {lo hi : ℕ} (h : InCell s lo hi) :
    InCell (op.apply s) lo hi := by
  obtain ⟨a,x,b,rfl,start,finish⟩ := h
  have raw : InCell (op.apply (a++x::b)) (vol a) (vol a+x.spell.length) := by
    cases op with
    | runs => simpa [FragmentPass.apply,List.replicate_succ] using run_cell a b x 0
    | half L => exact half_cell L a b x
  obtain ⟨p,y,q,eq,sa,sz⟩ := raw
  exact ⟨p,y,q,eq,sa.trans start,finish.trans sz⟩

private theorem clip_unit (L : Finset ParseSymbol) (rev : Bool) (s : W)
    (r : FragmentRow) (h : r∈(clipFragmentEnd (.half L) rev s).1) : r.2=1 := by
  cases s with
  | nil => simp [clipFragmentEnd] at h
  | cons x xs =>
    cases rev <;> by_cases q : x∈L <;> simp [clipFragmentEnd,q] at h
    all_goals subst r; rfl

private theorem edge_birth (lv : ℕ) {r : Option FragmentRow} {p : FragmentPiece}
    (h : p∈edgePiece lv r) : p.level=lv ∧ ∃ x∈r, p.arity=x.2 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,x,by simpa using hx,rfl⟩

private theorem births (lv : ℕ) (s : W) (ops : List FragmentPass) (p : FragmentPiece)
    (h : p∈fragmentCover lv s ops) : lv ≤ p.level ∧
    (1 < p.arity → ops[p.level-lv]?=some .runs) := by
  induction ops generalizing lv s with
  | nil =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    simp
  | cons op ops ih =>
    let z := fragmentCut op s
    have allowed (row : FragmentRow) (mem : row∈z.left ∨ row∈z.right) (big : 1 < row.2) : op=.runs := by
      cases op with
      | runs => rfl
      | half L =>
        have unit : row.2=1 := by
          rcases mem with l | r
          · exact clip_unit L false s _ l
          · exact clip_unit L true (clipFragmentEnd (.half L) false s).2.reverse _ r
        omega
    change p∈edgePiece lv z.left++fragmentCover (lv+1) (op.apply z.middle) ops++edgePiece lv z.right at h
    simp only [List.mem_append] at h
    rcases h with (left | middle) | right
    · obtain ⟨eq,row,mem,val⟩ := edge_birth lv left
      exact ⟨by omega,fun big => by simp [eq,allowed row (Or.inl mem) (by omega)]⟩
    · obtain ⟨start,cond⟩ := ih _ _ middle
      refine ⟨by omega,fun big => ?_⟩
      have index : p.level-lv = (p.level-(lv+1))+1 := by omega
      rw [index,List.getElem?_cons_succ]
      exact cond big
    · obtain ⟨eq,row,mem,val⟩ := edge_birth lv right
      exact ⟨by omega,fun big => by simp [eq,allowed row (Or.inr mem) (by omega)]⟩

private theorem path_at (layer : ℕ → W) (lv : ℕ) (ops : List FragmentPass)
    (path : CompressionPath layer lv ops) (k : ℕ) (op : FragmentPass)
    (eq : ops[k]?=some op) : layer (lv+k+1)=op.apply (layer (lv+k)) := by
  induction ops generalizing lv k with
  | nil => simp at eq
  | cons f fs ih =>
    cases k with
    | zero =>
      have e : f=op := by simpa using eq
      simpa [←e] using path.1
    | succ k =>
      have r := ih (lv+1) path.2 k (by simpa using eq)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using r

private theorem advance (layer : ℕ → W) (lv : ℕ) (ops : List FragmentPass)
    (path : CompressionPath layer lv ops) {i lo hi : ℕ} (min : lv ≤ i)
    (initial : InCell (layer i) lo hi) (d : ℕ) (within : i+d ≤ lv+ops.length) :
    InCell (layer (i+d)) lo hi := by
  induction d with
  | zero => exact initial
  | succ d ih =>
    let k := i+d-lv
    have hk : k < ops.length := by dsimp [k]; omega
    have stage := path_at layer lv ops path k ops[k] (List.getElem?_eq_getElem hk)
    have ix : lv+k=i+d := by dsimp [k]; omega
    rw [ix] at stage
    rw [show i+(d+1)=i+d+1 by omega,stage]
    exact rising _ (ih (by omega))

private theorem owner_at (p b : W) (x : ParseSymbol) (t : ℕ) (low : vol p ≤ t)
    (high : t < vol p+x.spell.length) : fragmentOwner (p++x::b) t=p.length := by
  induction p generalizing t with
  | nil => simpa [fragmentOwner] using high
  | cons y ys ih =>
    simp only [vc] at low high
    rw [List.cons_append,fragmentOwner,if_neg (by omega)]
    rw [ih _ (by omega) (by omega)]
    simp [Nat.add_comm]

private theorem one_hat {s : W} {lo n : ℕ} (h : InCell s lo (lo+n)) :
    (fragmentHat s lo n).card ≤ 1 := by
  obtain ⟨p,x,q,rfl,start,finish⟩ := h
  have sub : fragmentHat (p++x::q) lo n ⊆ {p.length} := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    have lt := Finset.mem_range.mp ht
    simpa using owner_at p q x (lo+t) (by omega) (by omega)
  simpa using Finset.card_le_card sub

private theorem hat_concat (s : W) (lo u v : ℕ) :
    (fragmentHat s lo (u+v)).card ≤ (fragmentHat s lo u).card+(fragmentHat s (lo+u) v).card := by
  apply le_trans (Finset.card_le_card (t := fragmentHat s lo u ∪ fragmentHat s (lo+u) v) ?_)
    (Finset.card_union_le _ _)
  intro w hw
  obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp hw
  have ht := Finset.mem_range.mp mt
  by_cases first : t < u
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr first,rfl⟩))
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨t-u,Finset.mem_range.mpr (by omega),congrArg (fragmentOwner s) (by omega)⟩

private theorem piece_moves (layer : ℕ → W) (lv j : ℕ) (ops : List FragmentPass)
    (path : CompressionPath layer lv ops) (within : j ≤ lv+ops.length)
    (p : FragmentPiece) (off : ℕ) (whereAt : PieceLocated layer off p)
    (min : lv ≤ p.level) (above : p.level < j)
    (bigRun : 1 < p.arity → ops[p.level-lv]?=some .runs) :
    InCell (layer j) off (off+vol p.tokens) := by
  obtain ⟨pos,a,b,base,tag⟩ := whereAt
  change vol a=off at tag
  by_cases single : p.arity=1
  · have one : p.tokens=[p.symbol] := by simp [FragmentPiece.tokens,single]
    have first : InCell (layer p.level) off (off+vol p.tokens) :=
      ⟨a,p.symbol,b,by simpa [one,List.append_assoc] using base,by omega,by simp only [one,←tag,vc,vn,Nat.add_zero,le_refl]⟩
    have moved := advance layer lv ops path min first (j-p.level) (by omega)
    rwa [show p.level+(j-p.level)=j by omega] at moved
  · have big : 1 < p.arity := by omega
    have first := path_at layer lv ops path (p.level-lv) .runs (bigRun big)
    rw [show lv+(p.level-lv)=p.level by omega] at first
    obtain ⟨n,ne⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have nt : p.tokens=List.replicate (n+1) p.symbol := by simp [FragmentPiece.tokens,ne]
    have nxt : InCell (layer (p.level+1)) off (off+vol p.tokens) := by
      rw [first,base,nt,←tag]
      exact run_cell a b p.symbol n
    have moved := advance layer lv ops path (by omega) nxt (j-(p.level+1)) (by omega)
    rwa [show p.level+1+(j-(p.level+1))=j by omega] at moved


private theorem letter_word (p : List ℕ) (l r : ℕ) (ok : l ≤ r) :
    p=p.take l++frag p l r++p.drop r := by
  have eq := List.take_append_drop (r-l) (p.drop l)
  rw [List.drop_drop,show l+(r-l)=r by omega] at eq
  rw [frag,List.append_assoc,eq,List.take_append_drop]


private theorem hat_split (w : W) (off a b : ℕ) :
    fragmentHat w off (a+b)=fragmentHat w off a ∪ fragmentHat w (off+a) b := by
  ext i
  constructor
  · intro hi
    obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp hi
    have low := Finset.mem_range.mp mt
    by_cases first : t < a
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr first,rfl⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨t-a,Finset.mem_range.mpr (by omega),congrArg (fragmentOwner w) (by omega)⟩
  · intro hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp h
      have low := Finset.mem_range.mp mt
      exact Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (by omega),rfl⟩
    · obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp h
      have low := Finset.mem_range.mp mt
      exact Finset.mem_image.mpr ⟨a+t,Finset.mem_range.mpr (by omega),congrArg (fragmentOwner w) (by omega)⟩

private theorem owner_row (a b : W) (x : ParseSymbol) (n i : ℕ)
    (hi : i∈fragmentHat (a++List.replicate n x++b) (vol a) (vol (List.replicate n x))) :
    (a++List.replicate n x++b)[i]?=some x := by
  induction n generalizing a with
  | zero => simp [fragmentHat] at hi
  | succ n ih =>
    obtain ⟨t,mt,eq⟩ := Finset.mem_image.mp hi
    have lim := Finset.mem_range.mp mt
    rw [List.replicate_succ,vc] at lim
    by_cases first : t < x.spell.length
    · have h := owner_at a (List.replicate n x++b) x (vol a+t) (by omega) (by omega)
      have job : i=a.length := by simpa only [←eq,List.replicate_succ,List.append_assoc,List.cons_append] using h
      rw [job,List.append_assoc,List.getElem?_append_right (by omega : a.length ≤ a.length)]
      simp [List.replicate_succ]
    · have rest : i∈fragmentHat ((a++[x])++List.replicate n x++b) (vol (a++[x])) (vol (List.replicate n x)) := by
        refine Finset.mem_image.mpr ⟨t-x.spell.length,Finset.mem_range.mpr (by omega),?_⟩
        rw [←eq]
        simp only [List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append,va,vc,vn,Nat.add_zero]
        congr 1
        omega
      simpa only [List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append] using ih (a++[x]) rest

private theorem dominant_sound (L : ℕ → W) (j off : ℕ) (ps : List FragmentPiece)
    (located : CoverLocated L off ps) {x : ℕ} (hit : x∈pieceDominants (L j) j off ps) :
    ∃ p∈ps, p.level=j ∧ (L j)[x]?=some p.symbol := by
  induction ps generalizing off with
  | nil => simp [pieceDominants] at hit
  | cons p ps ih =>
    rcases Finset.mem_union.mp hit with now | later
    · by_cases eq : p.level=j
      · simp only [if_pos eq] at now
        obtain ⟨_,a,b,base,tag⟩ := located.1
        rw [eq] at base
        rw [base,←tag] at now
        exact ⟨p,List.mem_cons_self,eq,by rw [base]; exact owner_row a b p.symbol p.arity x now⟩
      · simp [eq] at now
    · obtain ⟨q,m,w,v⟩ := ih _ located.2 later
      exact ⟨q,List.mem_cons_of_mem _ m,w,v⟩

private theorem lower_count (L : ℕ → W) (j off : ℕ) (ps : List FragmentPiece) (loc : CoverLocated L off ps)
    (one : ∀ p∈ps, p.level≠j → ∀ atPos, PieceLocated L atPos p →
      InCell (L j) atPos (atPos+vol p.tokens)) :
    ((fragmentHat (L j) off (coverSpelling ps).length) \ pieceDominants (L j) j off ps).card ≤ ps.length := by
  induction ps generalizing off with
  | nil => simp [coverSpelling,fragmentHat]
  | cons p ps ih =>
    let off' := off+vol p.tokens
    let h1 := fragmentHat (L j) off (vol p.tokens)
    let h2 := fragmentHat (L j) off' (coverSpelling ps).length
    let d2 := pieceDominants (L j) j off' ps
    have next : (h2 \ d2).card ≤ ps.length := ih _ loc.2 (fun z hz => one z (List.mem_cons_of_mem _ hz))
    change ((fragmentHat (L j) off ((fragmentSpelling p.tokens)++coverSpelling ps).length) \ _).card ≤ _
    rw [List.length_append,hat_split]
    change ((h1 ∪ h2) \ ((if p.level=j then h1 else ∅) ∪ d2)).card ≤ ps.length+1
    by_cases top : p.level=j
    · rw [if_pos top]
      have sub : (h1∪h2) \ (h1∪d2) ⊆ h2 \ d2 := by
        intro z hz
        simp only [Finset.mem_sdiff,Finset.mem_union,not_or] at *
        exact ⟨hz.1.resolve_left hz.2.1,hz.2.2⟩
      exact (Finset.card_le_card sub).trans (by omega)
    · rw [if_neg top,Finset.empty_union]
      have sub : (h1∪h2) \ d2 ⊆ h1 ∪ (h2 \ d2) := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨mem,no⟩
        exact Finset.mem_union.mpr ((Finset.mem_union.mp mem).imp_right (fun x => Finset.mem_sdiff.mpr ⟨x,no⟩))
      have bound : h1.card ≤ 1 := one_hat (one p List.mem_cons_self top _ loc.1)
      exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))

private theorem block_data (P A B : List ℕ) (ops : List FragmentPass) (L : ℕ → W) (j : ℕ)
    (path : CompressionPath L 0 ops) (base : L 0=(A++P++B).map ParseSymbol.letter)
    (inside : j ≤ ops.length) (fin : (L ops.length).length ≤ 1) (J : ℕ × ℕ)
    (ij : J.1 ≤ J.2) (bound : J.2 ≤ P.length) (level : patternLevelOracle P ops J.1 J.2 ≤ j) :
    let s := layerSlice (P.map ParseSymbol.letter) J.1 J.2
    let marked := blockDominants P ops (L j) j A.length J
    ((fragmentHat (L j) (A.length+J.1) (J.2-J.1)) \ marked).card ≤ 2*ops.length+1 ∧
    ∀ x∈marked, patternLevelOracle P ops J.1 J.2=j ∧
      ∃ c∈fragmentCover 0 s ops, c.level=j ∧ (L j)[x]?=some c.symbol := by
  let s := layerSlice (P.map ParseSymbol.letter) J.1 J.2
  have mapped : s=(frag P J.1 J.2).map ParseSymbol.letter := by simp [s,layerSlice,frag]
  have original := letter_word P J.1 J.2 ij
  have raw : A++P++B=(A++P.take J.1)++frag P J.1 J.2++(P.drop J.2++B) := by
    simpa only [List.append_assoc] using congrArg (fun w : List ℕ => A++w++B) original
  have emb : L 0=(A++P.take J.1).map ParseSymbol.letter++s++(P.drop J.2++B).map ParseSymbol.letter := by
    rw [base,mapped]
    simpa only [List.map_append] using congrArg (List.map ParseSymbol.letter) raw
  have vlet (p : List ℕ) : vol (p.map ParseSymbol.letter)=p.length := by
    simp [vol,fragmentSpelling,List.flatMap_map,ParseSymbol.spell]
  have plen : vol ((A++P.take J.1).map ParseSymbol.letter)=A.length+J.1 := by
    rw [vlet,List.length_append,List.length_take_of_le (ij.trans bound)]
  have slen : vol s=J.2-J.1 := by rw [mapped,vlet,frag,List.length_take,List.length_drop]; omega
  obtain ⟨string,closed⟩ := context_insensitive_fragment_cover 0 s ops
  obtain ⟨located,cap⟩ := closed L _ _ path emb
  change CoverLocated L (vol ((A++P.take J.1).map ParseSymbol.letter)) (fragmentCover 0 s ops) at located
  rw [plen] at located
  simp only [Nat.zero_add] at cap
  have top := ((monotone_fragment_levels s [] [] ops).2 0).1
  have cost := lower_count L j _ _ located (fun p hp ne atPos pLoc => by
    have b := top p hp
    change fragmentLevel s ops ≤ j at level
    exact piece_moves L 0 j ops path (by omega) p atPos pLoc (by omega) (by omega) (births 0 s ops p hp).2)
  have size := congrArg List.length string
  change _=vol s at size
  rw [slen] at size
  rw [size] at cost
  refine ⟨cost.trans (cap.trans (by omega)),?_⟩
  intro x mem
  obtain ⟨c,hc,ce,label⟩ := dominant_sound L j _ _ located mem
  have ht := top c hc
  change fragmentLevel s ops ≤ j at level
  change fragmentLevel s ops=j ∧ _
  exact ⟨by omega,c,hc,ce,label⟩

private abbrev Ix := ℕ × ℕ
private def covered (I : List Ix) : Finset ℕ := I.toFinset.biUnion (fun iv => Finset.Ico iv.1 iv.2)

private theorem ordered_tail (p : Ix) (tail : List Ix) (sorted : IsSortedDisjoint (p::tail)) :
    ∀ q∈tail, p.2 ≤ q.1 := by
  induction tail generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp sorted.2
    have ysrt : IsSortedDisjoint (y::ys) := ⟨fun z hz => sorted.1 z (List.mem_cons_of_mem _ hz),rest⟩
    intro q found
    rcases List.mem_cons.mp found with rfl | m
    · exact step
    · exact (step.trans (ysrt.1 y (by simp)).le).trans (ih y ysrt q m)

private theorem covered_count (I : List Ix) (sorted : IsSortedDisjoint I) :
    (covered I).card=(I.map ilen).sum := by
  induction I with
  | nil => simp [covered]
  | cons p ps ih =>
    have tail : IsSortedDisjoint ps := ⟨fun z hz => sorted.1 z (List.mem_cons_of_mem _ hz),sorted.2.tail⟩
    have dis : Disjoint (Finset.Ico p.1 p.2) (covered ps) := by
      apply Finset.disjoint_left.mpr
      intro i first later
      obtain ⟨q,hq,inQ⟩ := Finset.mem_biUnion.mp later
      have back := ordered_tail p ps sorted q (by simpa using hq)
      have lo := (Finset.mem_Ico.mp inQ).1
      have hi := (Finset.mem_Ico.mp first).2
      omega
    rw [show covered (p::ps)=Finset.Ico p.1 p.2 ∪ covered ps by simp [covered],Finset.card_union_of_disjoint dis]
    simp only [Nat.card_Ico,List.map_cons,List.sum_cons,ilen]
    rw [←ih tail]

private theorem window_coverage (P A B : List ℕ) (ops : List FragmentPass)
    (L : ℕ → List ParseSymbol) (j d : ℕ) (I : List (ℕ × ℕ)) (path : CompressionPath L 0 ops)
    (base : L 0=(A++P++B).map ParseSymbol.letter) (finished : (L ops.length).length ≤ 1)
    (inside : j ≤ ops.length) (srt : IsSortedDisjoint I) (valid : ∀ J∈I, J.2 ≤ P.length)
    (coverage : P.length ≤ (I.map ilen).sum+d)
    (levels : ∀ J∈I, patternLevelOracle P ops J.1 J.2 ≤ j) :
    let dom := alignedDominants P ops (L j) j A.length I
    ((fragmentHat (L j) A.length P.length) \ dom).card ≤ I.length*(2*ops.length+1)+d ∧
    ∀ x∈dom, ∃ J∈I, patternLevelOracle P ops J.1 J.2=j ∧
      ∃ c∈fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) J.1 J.2) ops,
        c.level=j ∧ (L j)[x]?=some c.symbol := by
  let dom := alignedDominants P ops (L j) j A.length I
  let missed (J : Ix) := (fragmentHat (L j) (A.length+J.1) (J.2-J.1)) \ blockDominants P ops (L j) j A.length J
  let holes := Finset.range P.length \ covered I
  let extra := holes.image (fun i => fragmentOwner (L j) (A.length+i))
  have rawSub : covered I ⊆ Finset.range P.length := by
    intro i hi
    obtain ⟨q,hq,qContains⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp qContains).2.trans_le (valid _ (by simpa using hq)))
  have gap : holes.card ≤ d := by
    change (Finset.range P.length \ covered I).card ≤ d
    rw [Finset.card_sdiff_of_subset rawSub,Finset.card_range,covered_count I srt]
    omega
  have residual : fragmentHat (L j) A.length P.length \ dom ⊆ I.toFinset.biUnion missed ∪ extra := by
    intro x hx
    obtain ⟨h,no⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨t,tin,eq⟩ := Finset.mem_image.mp h
    by_cases inBlock : t∈covered I
    · obtain ⟨q,hq,qt⟩ := Finset.mem_biUnion.mp inBlock
      have lo := (Finset.mem_Ico.mp qt).1
      have hi := (Finset.mem_Ico.mp qt).2
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
      · exact Finset.mem_image.mpr ⟨t-q.1,Finset.mem_range.mpr (by omega),
          (congrArg (fragmentOwner (L j)) (show (A.length+q.1)+(t-q.1)=A.length+t by omega)).trans eq⟩
      · intro contrary
        exact no (Finset.mem_biUnion.mpr ⟨q,hq,contrary⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨t,Finset.mem_sdiff.mpr ⟨tin,inBlock⟩,eq⟩
  have per := fun (J : Ix) (h : J∈I) => block_data P A B ops L j path base inside finished J
    (srt.1 J h).le (valid J h) (levels J h)
  constructor
  · have all := Finset.card_biUnion_le_card_mul I.toFinset missed (2*ops.length+1)
      (fun q hq => (per q (by simpa using hq)).1)
    have cap := all.trans (Nat.mul_le_mul_right _ I.toFinset_card_le)
    have out : extra.card ≤ d := Finset.card_image_le.trans gap
    exact (Finset.card_le_card residual).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add cap out))
  · intro x hx
    obtain ⟨q,hq,found⟩ := Finset.mem_biUnion.mp hx
    have mem : q∈I := by simpa using hq
    exact ⟨q,mem,(per q mem).2 x found⟩

private def positions (z : Ix) := List.range' z.1 (z.2-z.1)

private inductive Walk : ℕ → List Ix → ℕ → Prop
  | empty (n : ℕ) : Walk n [] n
  | cons {x : Ix} {tail : List Ix} {finish : ℕ} (more : x.1 < x.2) (next : Walk x.2 tail finish) :
      Walk x.1 (x::tail) finish

private theorem walk_props {a b : ℕ} {I : List Ix} (w : Walk a I b) :
    (∀ x∈I, x.1 < x.2) ∧ I.IsChain (fun x y => x.2=y.1) ∧
    (∀ x∈I.head?, x.1=a) ∧ (∀ x∈I.getLast?, x.2=b) ∧ (I=[] → a=b) := by
  induction w with
  | empty a => simp
  | @cons x tail fin positive next ih =>
    refine ⟨?_,?_,by simp,?_,by simp⟩
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact positive
      · exact ih.1 i m
    · cases tail with
      | nil => simp
      | cons q qs =>
        exact List.isChain_cons_cons.mpr ⟨(ih.2.2.1 q (by simp)).symm,ih.2.1⟩
    · cases tail with
      | nil => simpa using ih.2.2.2.2 rfl
      | cons q qs => simpa using ih.2.2.2.1

private theorem arrange (fuel : ℕ) (I : List Ix) (a b : ℕ) (ab : a ≤ b) (sz : I.length ≤ fuel)
    (bounds : ∀ i∈I, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b)
    (whole : (I.flatMap positions).Perm (List.range' a (b-a))) :
    ∃ B, B.Perm I ∧ Walk a B b := by
  induction fuel generalizing I a b with
  | zero =>
    have nil : I=[] := by simpa using sz
    subst I
    have e := whole.length_eq
    simp at e
    obtain rfl : b=a := by omega
    exact ⟨[],List.Perm.refl _,Walk.empty _⟩
  | succ fuel ih =>
    by_cases nil : I=[]
    · subst I
      have e := whole.length_eq
      simp at e
      obtain rfl : b=a := by omega
      exact ⟨[],List.Perm.refl _,Walk.empty _⟩
    · obtain ⟨first,has⟩ := List.exists_mem_of_ne_nil I nil
      have hfirst := bounds first has
      have allPos : a∈List.range' a (b-a) := by apply List.mem_range'_1.mpr; omega
      obtain ⟨x,mem,aOwn⟩ := List.mem_flatMap.mp (whole.mem_iff.mpr allPos)
      have covered := List.mem_range'_1.mp aOwn
      have xb := bounds x mem
      have xa : x.1=a := by omega
      obtain ⟨p,q,pop⟩ := List.mem_iff_append.mp mem
      have moved : (x::(p++q)).Perm I := by rw [pop]; exact List.perm_middle.symm
      have rows := (moved.flatMap_right positions).trans whole
      have rjoin : positions x ++ List.range' x.2 (b-x.2)=List.range' a (b-a) := by
        simpa only [positions,xa,Nat.one_mul,show a+(x.2-a)=x.2 by omega,
          show x.2-a+(b-x.2)=b-a by omega] using
          (List.range'_append (s:=a) (m:=x.2-a) (n:=b-x.2) (step:=1))
      rw [←rjoin,List.flatMap_cons] at rows
      have suffix := (List.perm_append_left_iff _).mp rows
      have restBound (y : Ix) (m : y∈p++q) : x.2 ≤ y.1 ∧ y.1 < y.2 ∧ y.2 ≤ b := by
        have iMem := moved.mem_iff.mp (List.mem_cons_of_mem _ m)
        have yb := bounds y iMem
        have firstY : y.1∈positions y := by apply List.mem_range'_1.mpr; omega
        have belongs := List.mem_range'_1.mp (suffix.mem_iff.mp (List.mem_flatMap.mpr ⟨y,m,firstY⟩))
        exact ⟨belongs.1,yb.2⟩
      have n : (p++q).length ≤ fuel := by rw [pop] at sz; simp at *; omega
      obtain ⟨B,hB,walk⟩ := ih (p++q) x.2 b xb.2.2 n restBound suffix
      exact ⟨x::B,(hB.cons x).trans moved,xa ▸ Walk.cons xb.2.1 walk⟩

private theorem start_sorted (m : ℕ) (I : List Ix) (ok : IsIntervalPartition m I) :
    ∃ B, B.Perm I ∧ IsSortedPartition m B := by
  have coverage : (I.flatMap positions).Perm (List.range' 0 (m-0)) := by
    change (I.flatMap (fun x => List.range' x.1 (x.2-x.1))).Perm _
    simpa [List.range_eq_range'] using ok.2
  obtain ⟨B,perm,walk⟩ := arrange I.length I 0 m (by omega) le_rfl
    (fun i hi => ⟨by omega,ok.1 i hi⟩) coverage
  obtain ⟨pos,chain,head,last,nil⟩ := walk_props walk
  exact ⟨B,perm,pos,chain,head,last,fun h => (nil h).symm⟩


private theorem slice_join (w : W) {l mid r : ℕ} (a : l ≤ mid) (b : mid ≤ r) :
    layerSlice w l mid++layerSlice w mid r=layerSlice w l r := by
  have e := List.take_add (l := w.drop l) (i := mid-l) (j := r-mid)
  simpa only [layerSlice,List.drop_drop,show l+(mid-l)=mid by omega,show mid-l+(r-mid)=r-l by omega] using e.symm

private theorem depth_le (w : W) (ops : List FragmentPass) : fragmentLevel w ops ≤ ops.length := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    rw [fragmentLevel]
    split
    · exact Nat.zero_le _
    · have r := ih (retainedFragment op w); simp; omega

private theorem list_highest (f : ℕ → ℕ → ℕ) (first : ℕ × ℕ) (tail : List (ℕ × ℕ))
    (chain : (first::tail).IsChain (fun u v => f v.1 v.2 ≤ f u.1 u.2))
    (q : ℕ × ℕ) (mem : q∈first::tail) : f q.1 q.2 ≤ f first.1 first.2 := by
  induction tail generalizing first with
  | nil =>
    obtain rfl : q=first := by simpa using mem
    exact le_rfl
  | cons x xs ih =>
    obtain ⟨top,rest⟩ := List.isChain_cons_cons.mp chain
    rcases List.mem_cons.mp mem with rfl | m
    · rfl
    · exact (ih x rest m).trans top


private theorem after_start (j : Ix) (xs : List Ix) (h : IsSortedDisjoint (j::xs)) :
    ∀ q∈xs, j.1 < q.1 := by
  induction xs generalizing j with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨valid,chain⟩ := h
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp chain
    have next : j.1 < y.1 := (valid j (by simp)).trans_le step
    intro q inTail
    rcases List.mem_cons.mp inTail with rfl | m
    · exact next
    · exact next.trans (ih y ⟨fun z hz => valid z (List.mem_cons_of_mem _ hz),rest⟩ q m)

private theorem distinct (J : List Ix) (h : IsSortedDisjoint J) : J.Nodup := by
  induction J with
  | nil => simp
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun bad => (Nat.lt_irrefl _) (after_start _ _ h x bad),ih ?_⟩
    exact ⟨fun j hj => h.1 _ (List.mem_cons_of_mem _ hj),h.2.tail⟩

private theorem tied_match (I B J : List Ix) (f : ℕ → ℕ → ℕ) (k d v : ℕ)
    (perm : B.Perm I) (top : ∀ i < k+1, f (I.getD i (0,0)).1 (I.getD i (0,0)).2=v)
    (size : k < I.length) (cost : d ≤ k) (nodup : J.Nodup)
    (plentiful : B.length ≤ (J.filter fun x => x∈B).length+d) :
    ∃ x∈J, x∈I ∧ f x.1 x.2=v := by
  let front := I.take (k+1)
  have common : ∃ x∈J, x∈front := by
    by_contra! no
    let intact := J.filter (fun x => x∈B)
    have sub : intact.toFinset ⊆ (I.drop (k+1)).toFinset := by
      intro x hx
      have item : x∈intact := by simpa using hx
      obtain ⟨xin,xb⟩ := List.mem_filter.mp item
      have xi : x∈I := perm.mem_iff.mp (by simpa using xb)
      have union : x∈front++I.drop (k+1) := by simpa [front] using xi
      exact List.mem_toFinset.mpr ((List.mem_append.mp union).resolve_left (no x xin))
    have cap := (Finset.card_le_card sub).trans (I.drop (k+1)).toFinset_card_le
    rw [List.toFinset_card_of_nodup (nodup.filter _),List.length_drop] at cap
    rw [perm.length_eq] at plentiful
    change I.length ≤ intact.length+d at plentiful
    change intact.length ≤ I.length-(k+1) at cap
    omega
  obtain ⟨x,inJ,inFront⟩ := common
  obtain ⟨ix,lt,e⟩ := List.mem_iff_getElem.mp inFront
  have above : ix < k+1 := by change ix < (I.take (k+1)).length at lt; simp at lt; omega
  have good : ix < I.length := by omega
  have eq : I[ix]=x := by simpa only [front,List.getElem_take] using e
  have hd := top ix above
  rw [←List.getElem_eq_getD (h:=good) (0,0),eq] at hd
  have memI : I[ix]∈I := List.getElem_mem _
  exact ⟨x,inJ,eq ▸ memI,hd⟩

private theorem aligned_cover (P X A B : List ℕ) (k v : ℕ) (I : List (ℕ × ℕ))
    (ops : List FragmentPass) (PL TL : ℕ → List ParseSymbol)
    (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (cost : ed P X ≤ k)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1) :
    ∃ J J' : List (ℕ × ℕ), J.length=J'.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint J' ∧
      (∀ a∈J, a.2 ≤ P.length) ∧ (∀ b∈J', b.2 ≤ X.length) ∧ v ≤ ops.length ∧
      (∃ x∈J, x∈I ∧ patternLevelOracle P ops x.1 x.2=v) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i < J.length) (h' : i < J'.length),
        frag P J[i].1 J[i].2=frag X J'[i].1 J'[i].2 ∧
        ∀ q < ilen J[i], ed (frag P 0 (J[i].2-q)) (frag X 0 (J'[i].2-q))+
          ed (frag P (J[i].2-q) P.length) (frag X (J'[i].2-q) X.length)=ed P X) ∧
      ((fragmentHat (PL v) 0 P.length) \ alignedDominants P ops (PL v) v 0 J).card
        ≤ (I.length+ed P X)*(2*ops.length+1)+ed P X ∧
      ((fragmentHat (TL v) A.length X.length) \ alignedDominants X ops (TL v) v A.length J').card
        ≤ (I.length+ed P X)*(2*ops.length+1)+ed P X ∧
      (∀ i∈alignedDominants P ops (PL v) v 0 J, ∃ t∈J, patternLevelOracle P ops t.1 t.2=v ∧
        ∃ c∈fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) t.1 t.2) ops, c.level=v ∧ (PL v)[i]?=some c.symbol) ∧
      (∀ i∈alignedDominants X ops (TL v) v A.length J', ∃ t∈J', patternLevelOracle X ops t.1 t.2=v ∧
        ∃ c∈fragmentCover 0 (layerSlice (X.map ParseSymbol.letter) t.1 t.2) ops, c.level=v ∧ (TL v)[i]?=some c.symbol) := by
  obtain ⟨S,perm,sorted⟩ := start_sorted _ _ part.1
  have large : ed P X < S.length := by rw [perm.length_eq]; exact cost.trans_lt part.2.1
  obtain ⟨J,T,eq,sJ,sT,inT,⟨num,total,sub⟩,equal,preserved,opt⟩ := lemma_7_1 P X S (ed P X) sorted rfl large
  let f := patternLevelOracle P ops
  have intact := tied_match I S J f k (ed P X) v perm part.2.2.1 part.2.1 cost (distinct J sJ) preserved.2
  have top : (∀ t∈I, f t.1 t.2 ≤ v) ∧ v ≤ ops.length := by
    obtain ⟨_,many,fixed,chain⟩ := part
    cases I with
    | nil => simp at many
    | cons hd tl =>
      have first : f hd.1 hd.2=v := by simpa [f] using fixed 0 (by omega)
      exact ⟨fun t m => (list_highest f hd tl chain t m).trans first.le,first ▸ depth_le _ _⟩
  have pFacts (x : Ix) (hx : x∈J) : x.2 ≤ P.length ∧ f x.1 x.2 ≤ v := by
    obtain ⟨q,mem,contain⟩ := sub x hx
    have inI := perm.mem_iff.mp mem
    let s := P.map ParseSymbol.letter
    have ne := sJ.1 x hx
    have form : layerSlice s q.1 q.2=layerSlice s q.1 x.1++layerSlice s x.1 x.2++layerSlice s x.2 q.2 := by
      rw [slice_join _ contain.1 ne.le,slice_join _ (contain.1.trans ne.le) contain.2]
    have md := (monotone_fragment_levels (layerSlice s x.1 x.2) (layerSlice s q.1 x.1) (layerSlice s x.2 q.2) ops).1
    rw [←form] at md
    exact ⟨contain.2.trans (part.1.1 q inI).2,md.trans (top.1 q inI)⟩
  have tLevels (x : Ix) (hx : x∈T) : patternLevelOracle X ops x.1 x.2 ≤ v := by
    obtain ⟨i,hi,ex⟩ := List.mem_iff_getElem.mp hx
    have hj : i < J.length := by simpa [eq] using hi
    have good := (pFacts J[i] (List.getElem_mem _)).2
    have words := equal i hj hi
    rw [ex] at words
    have valsEq : patternLevelOracle X ops x.1 x.2=f J[i].1 J[i].2 := by
      simpa only [f,patternLevelOracle,layerSlice,frag,List.map_drop,List.map_take] using
        congrArg (fun word : List ℕ => fragmentLevel (word.map ParseSymbol.letter) ops) words
    exact valsEq ▸ good
  have lengths : J.map ilen=T.map ilen := by
    apply List.ext_getElem (by simp [eq])
    intro i hJ hT
    have hj : i < J.length := by simpa using hJ
    have ht : i < T.length := by simpa using hT
    have same := congrArg List.length (equal i hj ht)
    have jend := (pFacts J[i] (List.getElem_mem _)).1
    have tend := inT T[i] (List.getElem_mem _)
    simp only [frag,List.length_take,List.length_drop] at same
    simp only [List.getElem_map,ilen]
    omega
  have onP := window_coverage P [] [] ops PL v (ed P X) J pp (by simpa using p0) pf top.2 sJ
    (fun x hx => (pFacts x hx).1) ((le_max_left _ _).trans total) (fun x hx => (pFacts x hx).2)
  have xc : X.length ≤ (T.map ilen).sum+ed P X := by rw [←lengths]; exact (le_max_right _ _).trans total
  have onT := window_coverage X A B ops TL v (ed P X) T tp t0 tf top.2 sT inT xc tLevels
  rw [perm.length_eq] at num
  have product := Nat.mul_le_mul_right (2*ops.length+1) num
  have productT : T.length*(2*ops.length+1) ≤ (I.length+ed P X)*(2*ops.length+1) := by simpa [←eq] using product
  refine ⟨J,T,eq,sJ,sT,(fun x m => (pFacts x m).1),inT,top.2,intact,num,fun i h h' => ⟨(equal i h h').symm,opt i h h'⟩,
    onP.1.trans (Nat.add_le_add_right product _),onT.1.trans (Nat.add_le_add_right productT _),onP.2,onT.2⟩

end CoverageProof
private theorem extend_radius (s : W) {i a b : ℕ} (near : NearRunEnd s i a) (le : a ≤ b) : NearRunEnd s i b := by
  obtain ⟨e,lower,cap,mem,same⟩ := near
  exact ⟨e,lower,by omega,mem,same⟩

private theorem near_candidate (s : W) (i a : ℕ) (near : NearRunEnd s i a) : i∈patternSplitNodes s a := by
  obtain ⟨e,low,hi,edge,_⟩ := near
  have found := (ends_spec s e).mp edge
  exact (splits_spec s a i).mpr ⟨low.trans_lt found.1,e,Or.inr found,hi,by omega⟩

theorem solution (P X A B : List ℕ) (k v : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1) :
    let beta := (I.length+ed P X)*(2*ops.length+1)+ed P X
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ t∈J, t.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ v ≤ ops.length ∧
      (∃ x∈J, x∈I ∧ patternLevelOracle P ops x.1 x.2=v) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      let M := alignedStiffenerMarks P ops v J T
      PS=M.image (fun z => fragmentOwner (PL v) z.1) ∧ TS=M.image (fun z => fragmentOwner (TL v) (A.length+z.2)) ∧
      (∀ z∈M, AlignedMarkEnds P X A (PL v) (TL v) z) ∧ (∀ u∈M, ∀ t∈M, u.1 ≤ t.1 → u.2 ≤ t.2) ∧
      ((fragmentHat (PL v) 0 P.length) \ PS).card ≤ beta ∧ ((fragmentHat (TL v) A.length X.length) \ TS).card ≤ beta ∧
      ((∃ i∈PS, ∃ j∈PS, (PL v)[i]?≠(PL v)[j]?) →
        ∃ (pi ti p q : ℕ) (sym : ParseSymbol), pi∈PS ∧ ti∈TS ∧ pi∈patternSplitNodes (PL v) beta ∧
          NearRunEnd (PL v) pi beta ∧ NearRunEnd (TL v) ti beta ∧
          (PL v)[pi]?=some sym ∧ (TL v)[ti]?=some sym ∧
          (fragmentSpelling ((PL v).take (pi+1))).length=p ∧
          (fragmentSpelling ((TL v).take (ti+1))).length=A.length+q ∧
          0<p ∧ p ≤ P.length ∧ 0<q ∧ q ≤ X.length ∧
          ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X) := by
  obtain ⟨J,T,len,sj,st,jv,tv,vBound,intact,count,align,pCap,tCap,_,_⟩ :=
    CoverageProof.aligned_cover P X A B k v I ops PL TL part cost pp tp p0 t0 pf tf
  let M := alignedStiffenerMarks P ops v J T
  let pi := fun z : Ix => fragmentOwner (PL v) z.1
  let ti := fun z : Ix => fragmentOwner (TL v) (A.length+z.2)
  let tag := fun i : ℕ => (PL v)[fragmentOwner (PL v) i]?
  let beta := (I.length+ed P X)*(2*ops.length+1)+ed P X
  obtain ⟨pImg,tImg,sound,sorted⟩ := actual_marks P X A B v ops PL TL p0 t0 pp tp J T len sj st jv tv align
  refine ⟨J,T,len,sj,st,jv,tv,vBound,intact,count,fun i h h' => (align i h h').1,pImg,tImg,sound,sorted,pCap,tCap,?_⟩
  change alignedDominants P ops (PL v) v 0 J=M.image pi at pImg
  change alignedDominants X ops (TL v) v A.length T=M.image ti at tImg
  rintro ⟨i,im,j,jm,diff⟩
  rw [pImg] at im jm
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp im
  obtain ⟨b,mb,rfl⟩ := Finset.mem_image.mp jm
  change tag a.1≠tag b.1 at diff
  have unequal : a.1≠b.1 := fun e => diff (by rw [e])
  have next : ∃ u∈M, ∃ z∈M, u.1<z.1 ∧ tag u.1≠tag z.1 ∧ ∀ q∈M, q.1 ≤ u.1 ∨ z.1 ≤ q.1 := by
    rcases lt_or_gt_of_ne unequal with lt | gt
    · exact nearest_left M tag a b ma mb lt diff
    · exact nearest_left M tag b a mb ma gt diff.symm
  obtain ⟨u,um,z,zm,uz,tags,gap⟩ := next
  obtain ⟨x,p,q,up,pb,uq,qb,ux,ut,pe,qe,cut⟩ := sound u um
  obtain ⟨y,p',q',zp,pb',zq,qb',zy,zt,_,_,_⟩ := sound z zm
  have nd : x≠y := by intro eq; apply tags; change (PL v)[pi u]?=(PL v)[pi z]?; rw [ux,zy,eq]
  have publicPos := positive_layer PL ops v P pp p0 vBound
  have textPos := positive_layer TL ops v (A++X++B) tp t0 vBound
  have textDiff : (TL v)[ti u]?≠(TL v)[ti z]? := by rw [ut,zt]; simpa using nd
  have increasing : u.2<z.2 := lt_of_le_of_ne (sorted u um z zm uz.le) (fun eq => textDiff (by simp [ti,eq]))
  have pn : NearRunEnd (PL v) (pi u) beta := by
    apply extend_radius (PL v) _ pCap
    change NearRunEnd (PL v) (fragmentOwner (PL v) u.1) _
    rw [←Nat.zero_add u.1]
    apply nearby_in_hat (PL v) publicPos 0 P.length _ u.1 z.1 (by omega) (by omega) uz
    · simpa only [Nat.zero_add] using tags
    · rw [Nat.zero_add,zy]; exact Option.some_ne_none y
    · intro idx mem
      rw [pImg] at mem
      obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp mem
      rcases gap _ nm with left | right
      · exact Or.inl (by simpa only [Nat.zero_add] using owner_mono (PL v) left)
      · exact Or.inr (by simpa only [Nat.zero_add] using owner_mono (PL v) right)
  have tn : NearRunEnd (TL v) (ti u) beta := by
    apply extend_radius (TL v) _ tCap
    apply nearby_in_hat (TL v) textPos A.length X.length _ u.2 z.2 (by omega) (by omega) increasing textDiff
    · simpa only [zt] using (show some y≠none from Option.some_ne_none y)
    · intro idx mem
      rw [tImg] at mem
      obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp mem
      rcases gap _ nm with left | right
      · exact Or.inl (owner_mono (TL v) (Nat.add_le_add_left (sorted n nm u um left) A.length))
      · exact Or.inr (owner_mono (TL v) (Nat.add_le_add_left (sorted z zm n nm right) A.length))
  refine ⟨pi u,ti u,p,q,x,?_,?_,near_candidate _ _ _ pn,pn,tn,ux,ut,pe,qe,by omega,pb,by omega,qb,cut⟩
  · rw [pImg]; exact Finset.mem_image.mpr ⟨u,um,rfl⟩
  · rw [tImg]; exact Finset.mem_image.mpr ⟨u,um,rfl⟩
