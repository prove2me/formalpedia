-- Prove2me | solution 1 for DynApproxIdx.Main.native_local_hamming_anchors
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:16:43.80645+00:00
-- url     : https://prove2.me/submissions/5b130da2-d4ff-4306-b138-a26318ec8df2

import Definitions.hex_57.hex_ef.Def_DynApproxIdx_Main_NearbyParseDefects
import Definitions.hex_4e.hex_7d.Def_DynApproxIdx_Main_SingleSymbolHat
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_monotone_fragment_levels
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Theorems.hex_63.hex_e3.Thm_DynApproxIdx_Main_token_periodic_decomposition
import Theorems.hex_0b.hex_ed.Thm_DynApproxIdx_Main_lemma_7_5
import Definitions.hex_4e.hex_3b.Def_DynApproxIdx_Main_DominatingHat
import Theorems.hex_49.hex_9c.Thm_DynApproxIdx_Main_lemma_7_2
import Definitions.hex_94.hex_9a.Def_DynApproxIdx_Main_AlignedStiffenerMarks
import Definitions.hex_48.hex_3c.Def_DynApproxIdx_Main_HammingRunMarks
import Definitions.hex_ff.hex_f6.Def_DynApproxIdx_Main_LocalRunContext
import Theorems.hex_c5.hex_79.Thm_DynApproxIdx_Main_native_pattern_split

namespace HInitial
namespace HOffset
open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private theorem vletters (P : List ℕ) : (fragmentSpelling (P.map ParseSymbol.letter)).length=P.length := by
  simp [fragmentSpelling,List.flatMap_map,ParseSymbol.spell]

private theorem letter_word (p : List ℕ) (l r : ℕ) (ok : l ≤ r) :
    p=p.take l++frag p l r++p.drop r := by
  have eq := List.take_append_drop (r-l) (p.drop l)
  rw [List.drop_drop,show l+(r-l)=r by omega] at eq
  rw [frag,List.append_assoc,eq,List.take_append_drop]

private abbrev vol (s : W) := (fragmentSpelling s).length
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by simp [vol,fragmentSpelling]

private theorem owner_at (p b : W) (x : ParseSymbol) (t : ℕ) (low : vol p ≤ t)
    (high : t < vol p+x.spell.length) : fragmentOwner (p++x::b) t=p.length := by
  induction p generalizing t with
  | nil => simpa [fragmentOwner] using high
  | cons y ys ih =>
    simp only [vc] at low high
    rw [List.cons_append,fragmentOwner,if_neg (by omega)]
    rw [ih _ (by omega) (by omega)]
    simp [Nat.add_comm]

private theorem mark_image (s : W) (j off : ℕ) (ps : List FragmentPiece) :
    pieceDominants s j off ps=(dominatingOffsets j ps).image (fun t => fragmentOwner s (off+t)) := by
  induction ps generalizing off with
  | nil => simp [pieceDominants,dominatingOffsets]
  | cons p ps ih =>
    by_cases eq : p.level=j <;>
      simp [pieceDominants,dominatingOffsets,eq,fragmentHat,ih,Finset.image_union,Finset.image_image,Function.comp_def,Nat.add_assoc]

private theorem repeated_node (a b : W) (x : ParseSymbol) (n t : ℕ) (lt : t<n*x.spell.length) :
    let w := a++List.replicate n x++b
    let i := fragmentOwner w (vol a+t)
    let e := (t/x.spell.length+1)*x.spell.length
    t<e ∧ e≤n*x.spell.length ∧ w[i]?=some x ∧ vol (w.take (i+1))=vol a+e := by
  let q := x.spell.length
  let k := t/q
  have pos : 0<q := by
    by_contra! h
    have z : x.spell.length=0 := by omega
    simp [z] at lt
  have kin : k<n := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have low : k*q≤t := Nat.div_mul_le_self t q
  have rem := Nat.mod_lt t pos
  have decomp : k*q+t%q=t := by simpa [k,Nat.mul_comm] using Nat.div_add_mod t q
  have high : t<k*q+q := by omega
  have lim : (k+1)*q ≤ n*q := Nat.mul_le_mul_right q kin
  let pre := a++List.replicate k x
  let suf := List.replicate (n-k-1) x++b
  have wform : a++List.replicate n x++b=pre++x::suf := by
    have nums : n=k+(n-k-1+1) := by omega
    calc
      _ = a++(List.replicate k x++List.replicate (n-k-1+1) x)++b := by rw [←List.replicate_add,←nums]
      _ = _ := by simp [pre,suf,List.replicate_succ,List.append_assoc]
  have whereAt : fragmentOwner (pre++x::suf) (vol a+t)=pre.length := by
    apply owner_at
    · change vol (a++List.replicate k x) ≤ _; simp only [va,vr]; exact Nat.add_le_add_left low _
    · change _ < vol (a++List.replicate k x)+x.spell.length; simp only [va,vr,Nat.add_assoc]; exact Nat.add_lt_add_left high _
  have endForm : (pre++x::suf).take (pre.length+1)=pre++[x] := by
    have form : pre++x::suf=(pre++[x])++suf := by simp
    rw [form,show pre.length+1=(pre++[x]).length by simp,List.take_left]
  dsimp only
  rw [wform,whereAt,endForm]
  refine ⟨by change t<(k+1)*q; rwa [Nat.succ_mul],lim,?_,?_⟩
  · simp
  · simp [pre,k,q,Nat.succ_mul]

private theorem piece_matches (PL TL : ℕ → W) (v po toff : ℕ) (ps : List FragmentPiece)
    (ploc : CoverLocated PL po ps) (tloc : CoverLocated TL toff ps) (d : ℕ) (hit : d∈dominatingOffsets v ps) :
    let pi := fragmentOwner (PL v) (po+d)
    let ti := fragmentOwner (TL v) (toff+d)
    ∃ (sym : ParseSymbol) (e : ℕ), d<e ∧ e≤(coverSpelling ps).length ∧
      (PL v)[pi]?=some sym ∧ (TL v)[ti]?=some sym ∧
      vol ((PL v).take (pi+1))=po+e ∧ vol ((TL v).take (ti+1))=toff+e := by
  induction ps generalizing po toff d with
  | nil => simp [dominatingOffsets] at hit
  | cons p ps ih =>
    change d∈(_ ∪ _) at hit
    rcases Finset.mem_union.mp hit with now | later
    · by_cases atV : p.level=v
      · have member : d<vol p.tokens := by simpa [atV] using now
        obtain ⟨_,a,b,pw,poff⟩ := ploc.1
        obtain ⟨_,c,f,tw,tstart⟩ := tloc.1
        rw [atV] at pw tw
        change vol a=po at poff
        change vol c=toff at tstart
        have less : d<p.arity*p.symbol.spell.length := by simpa [FragmentPiece.tokens] using member
        have pNode := repeated_node a b p.symbol p.arity d less
        have tNode := repeated_node c f p.symbol p.arity d less
        let e := (d/p.symbol.spell.length+1)*p.symbol.spell.length
        let pi := fragmentOwner (PL v) (po+d)
        let ti := fragmentOwner (TL v) (toff+d)
        have pd : d<e ∧ e≤vol p.tokens ∧ (PL v)[pi]?=some p.symbol ∧ vol ((PL v).take (pi+1))=po+e := by
          simpa only [e,pi,pw,←poff,FragmentPiece.tokens,vr] using pNode
        have td : d<e ∧ e≤vol p.tokens ∧ (TL v)[ti]?=some p.symbol ∧ vol ((TL v).take (ti+1))=toff+e := by
          simpa only [e,ti,tw,←tstart,FragmentPiece.tokens,vr] using tNode
        refine ⟨p.symbol,e,pd.1,?_,pd.2.2.1,td.2.2.1,pd.2.2.2,td.2.2.2⟩
        have ee : (coverSpelling (p::ps)).length=vol p.tokens+(coverSpelling ps).length := by simp [coverSpelling,vol]
        rw [ee]; omega
      · simp [atV] at now
    · obtain ⟨d',mem,rfl⟩ := Finset.mem_image.mp later
      obtain ⟨sym,e,above,cap,pt,tt,pe,te⟩ := ih _ _ ploc.2 tloc.2 d' mem
      refine ⟨sym,vol p.tokens+e,by change vol p.tokens+d' < _; omega,?_,?_,?_,?_,?_⟩
      · change _ ≤ (fragmentSpelling p.tokens++coverSpelling ps).length
        simp only [List.length_append]; change _ ≤ vol p.tokens+_; omega
      · simpa only [Nat.add_assoc] using pt
      · simpa only [Nat.add_assoc] using tt
      · simpa only [vol,Nat.add_assoc] using pe
      · simpa only [vol,Nat.add_assoc] using te

private theorem layer_letters (s : List ℕ) (l r : ℕ) : layerSlice (s.map ParseSymbol.letter) l r=(frag s l r).map ParseSymbol.letter := by
  simp [layerSlice,frag]

private theorem facts (P X A B : List ℕ) (u t : ℕ × ℕ) (v : ℕ) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (pu : u.1<u.2) (pr : u.2≤P.length) (xt : t.1<t.2) (xr : t.2≤X.length)
    (copy : frag P u.1 u.2=frag X t.1 t.2)
    (cut : ∀ i < ilen u, u.2-i=t.2-i) :
    let D := blockDominatingOffsets P ops v u
    D=blockDominatingOffsets X ops v t ∧
    blockDominants P ops (PL v) v 0 u=D.image (fun d => fragmentOwner (PL v) (u.1+d)) ∧
    blockDominants X ops (TL v) v A.length t=D.image (fun d => fragmentOwner (TL v) (A.length+t.1+d)) ∧
    ∀ d∈D, ∃ (x : ParseSymbol) (e : ℕ), d<e ∧ e≤ ilen u ∧
      let pi := fragmentOwner (PL v) (u.1+d)
      let ti := fragmentOwner (TL v) (A.length+t.1+d)
      (PL v)[pi]?=some x ∧ (TL v)[ti]?=some x ∧
      (fragmentSpelling ((PL v).take (pi+1))).length=u.1+e ∧
      (fragmentSpelling ((TL v).take (ti+1))).length=A.length+(t.1+e) ∧
      u.1+e=t.1+e := by
  let s := (frag P u.1 u.2).map ParseSymbol.letter
  let ps := fragmentCover 0 s ops
  have eq : blockDominatingOffsets P ops v u=blockDominatingOffsets X ops v t := by simp [blockDominatingOffsets,layer_letters,copy]
  refine ⟨eq,?_,?_,?_⟩
  · simpa only [blockDominants,blockDominatingOffsets,Nat.zero_add] using mark_image (PL v) v (0+u.1) (fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) u.1 u.2) ops)
  · rw [eq]; exact mark_image _ _ _ _
  · intro d hd
    have mem : d∈dominatingOffsets v ps := by simpa [blockDominatingOffsets,layer_letters,ps,s] using hd
    have pSpan : (frag P u.1 u.2).length=u.2-u.1 := by simp [frag]; omega
    have xSpan : (frag X t.1 t.2).length=t.2-t.1 := by simp [frag]; omega
    have coincide : u.2-u.1=t.2-t.1 := by rw [←pSpan,←xSpan,copy]
    obtain ⟨words,works⟩ := context_insensitive_fragment_cover 0 s ops
    have pspl : PL 0=(P.take u.1).map ParseSymbol.letter++s++(P.drop u.2).map ParseSymbol.letter := by
      rw [p0]
      simpa only [s,List.map_append] using congrArg (List.map ParseSymbol.letter) (letter_word P u.1 u.2 pu.le)
    have tspl : TL 0=(A++X.take t.1).map ParseSymbol.letter++s++(X.drop t.2++B).map ParseSymbol.letter := by
      rw [t0]
      have raw : A++X++B=(A++X.take t.1)++frag X t.1 t.2++(X.drop t.2++B) := by
        simpa only [List.append_assoc] using congrArg (fun w : List ℕ => A++w++B) (letter_word X t.1 t.2 xt.le)
      simpa only [s,copy,List.map_append] using congrArg (List.map ParseSymbol.letter) raw
    have ph := (works _ _ _ pp pspl).1
    have th := (works _ _ _ tp tspl).1
    rw [vletters,List.length_take_of_le (pu.le.trans pr)] at ph
    rw [vletters,List.length_append,List.length_take_of_le (xt.le.trans xr)] at th
    obtain ⟨sym,e,high,lim,pi,ti,pend,tend⟩ := piece_matches PL TL v u.1 (A.length+t.1) ps ph th d mem
    have cap : e≤u.2-u.1 := by simpa only [ps,words,s,vletters,pSpan] using lim
    have q : u.2-(u.1+e)< ilen u := by unfold ilen; omega
    have fact := cut (u.2-(u.1+e)) q
    have ppos : u.2-(u.2-(u.1+e))=u.1+e := by omega
    have tpos : t.2-(u.2-(u.1+e))=t.1+e := by omega
    rw [ppos,tpos] at fact
    exact ⟨sym,e,high,cap,pi,ti,pend,by simpa only [Nat.add_assoc] using tend,fact⟩

end HOffset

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
      ∀ q < ilen J[i], J[i].2-q=T[i].2-q) :
    let M := alignedStiffenerMarks P ops v J T
    alignedDominants P ops (PL v) v 0 J=M.image (fun z => fragmentOwner (PL v) z.1) ∧
    alignedDominants X ops (TL v) v A.length T=M.image (fun z => fragmentOwner (TL v) (A.length+z.2)) ∧
    (∀ z∈M, HammingMarkEnds P X A (PL v) (TL v) z) ∧
    ∀ u∈M, ∀ t∈M, u.1 ≤ t.1 → u.2 ≤ t.2 := by
  let M := alignedStiffenerMarks P ops v J T
  let j := fun i : ℕ => J.getD i (0,0)
  let t := fun i : ℕ => T.getD i (0,0)
  let D := fun i : ℕ => blockDominatingOffsets P ops v (j i)
  have facts (i : ℕ) (hi : i<J.length) : (j i).2 ≤ P.length ∧ (t i).2 ≤ X.length ∧
      ilen (j i)=ilen (t i) ∧
      blockDominants P ops (PL v) v 0 (j i)=(D i).image (fun d => fragmentOwner (PL v) ((j i).1+d)) ∧
      blockDominants X ops (TL v) v A.length (t i)=(D i).image (fun d => fragmentOwner (TL v) (A.length+(t i).1+d)) ∧
      ∀ d∈D i, d< ilen (j i) ∧ HammingMarkEnds P X A (PL v) (TL v) ((j i).1+d,(t i).1+d) := by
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
    obtain ⟨_,pe,te,all⟩ := HOffset.facts P X A B (j i) (t i) v ops PL TL p0 t0 pp tp dP rightP dT rightT copied.1 copied.2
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
    (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (sameSize : X.length=P.length) (cost : HammingSumset729.Approximation.distance P X ≤ k)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1) :
    ∃ J J' : List (ℕ × ℕ), J.length=J'.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint J' ∧
      (∀ a∈J, a.2 ≤ P.length) ∧ (∀ b∈J', b.2 ≤ X.length) ∧ v ≤ ops.length ∧
      (∃ x∈J, x∈I ∧ patternLevelOracle P ops x.1 x.2=v) ∧ J.length ≤ I.length+HammingSumset729.Approximation.distance P X ∧
      (∀ (i : ℕ) (h : i < J.length) (h' : i < J'.length),
        frag P J[i].1 J[i].2=frag X J'[i].1 J'[i].2 ∧
        ∀ q < ilen J[i], J[i].2-q=J'[i].2-q) ∧
      ((fragmentHat (PL v) 0 P.length) \ alignedDominants P ops (PL v) v 0 J).card
        ≤ (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X ∧
      ((fragmentHat (TL v) A.length X.length) \ alignedDominants X ops (TL v) v A.length J').card
        ≤ (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X ∧
      (∀ i∈alignedDominants P ops (PL v) v 0 J, ∃ t∈J, patternLevelOracle P ops t.1 t.2=v ∧
        ∃ c∈fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) t.1 t.2) ops, c.level=v ∧ (PL v)[i]?=some c.symbol) ∧
      (∀ i∈alignedDominants X ops (TL v) v A.length J', ∃ t∈J', patternLevelOracle X ops t.1 t.2=v ∧
        ∃ c∈fragmentCover 0 (layerSlice (X.map ParseSymbol.letter) t.1 t.2) ops, c.level=v ∧ (TL v)[i]?=some c.symbol) := by
  obtain ⟨S,perm,sorted⟩ := start_sorted _ _ part.1
  have large : HammingSumset729.Approximation.distance P X < S.length := by rw [perm.length_eq]; exact cost.trans_lt part.2.1
  obtain ⟨J,sJ,⟨num,total,sub⟩,equal,preserved⟩ := lemma_7_2 P X sameSize S (HammingSumset729.Approximation.distance P X) sorted rfl large
  let f := patternLevelOracle P ops
  have intact := tied_match I S J f k (HammingSumset729.Approximation.distance P X) v perm part.2.2.1 part.2.1 cost (distinct J sJ) preserved.2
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
  have tLevels (x : Ix) (hx : x∈J) : patternLevelOracle X ops x.1 x.2 ≤ v := by
    have valsEq : patternLevelOracle X ops x.1 x.2=f x.1 x.2 := by
      simpa only [f,patternLevelOracle,layerSlice,frag,List.map_drop,List.map_take] using
        congrArg (fun word : List ℕ => fragmentLevel (word.map ParseSymbol.letter) ops) (equal x hx)
    exact valsEq ▸ (pFacts x hx).2
  have onP := window_coverage P [] [] ops PL v (HammingSumset729.Approximation.distance P X) J pp (by simpa using p0) pf top.2 sJ
    (fun x hx => (pFacts x hx).1) total (fun x hx => (pFacts x hx).2)
  have onT := window_coverage X A B ops TL v (HammingSumset729.Approximation.distance P X) J tp t0 tf top.2 sJ
    (fun x hx => sameSize ▸ (pFacts x hx).1) (sameSize ▸ total) tLevels
  rw [perm.length_eq] at num
  have product := Nat.mul_le_mul_right (2*ops.length+1) num
  refine ⟨J,J,rfl,sJ,sJ,(fun x m => (pFacts x m).1),(fun x m => sameSize ▸ (pFacts x m).1),top.2,intact,num,
    (fun i h _ => ⟨(equal _ (List.getElem_mem h)).symm,fun _ _ => rfl⟩),
    onP.1.trans (Nat.add_le_add_right product _),onT.1.trans (Nat.add_le_add_right product _),onP.2,onT.2⟩

end CoverageProof
private theorem extend_radius (s : W) {i a b : ℕ} (near : NearRunEnd s i a) (le : a ≤ b) : NearRunEnd s i b := by
  obtain ⟨e,lower,cap,mem,same⟩ := near
  exact ⟨e,lower,by omega,mem,same⟩

private theorem near_candidate (s : W) (i a : ℕ) (near : NearRunEnd s i a) : i∈patternSplitNodes s a := by
  obtain ⟨e,low,hi,edge,_⟩ := near
  have found := (ends_spec s e).mp edge
  exact (splits_spec s a i).mpr ⟨low.trans_lt found.1,e,Or.inr found,hi,by omega⟩

private theorem hmarked (P X A B : List ℕ) (k v : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v)
    (sameSize : X.length=P.length) (cost : HammingSumset729.Approximation.distance P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1) :
    let beta := (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ t∈J, t.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ v ≤ ops.length ∧
      (∃ x∈J, x∈I ∧ patternLevelOracle P ops x.1 x.2=v) ∧ J.length ≤ I.length+HammingSumset729.Approximation.distance P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      let M := alignedStiffenerMarks P ops v J T
      PS=M.image (fun z => fragmentOwner (PL v) z.1) ∧ TS=M.image (fun z => fragmentOwner (TL v) (A.length+z.2)) ∧
      (∀ z∈M, HammingMarkEnds P X A (PL v) (TL v) z) ∧ (∀ u∈M, ∀ t∈M, u.1 ≤ t.1 → u.2 ≤ t.2) ∧
      ((fragmentHat (PL v) 0 P.length) \ PS).card ≤ beta ∧ ((fragmentHat (TL v) A.length X.length) \ TS).card ≤ beta ∧
      ((∃ i∈PS, ∃ j∈PS, (PL v)[i]?≠(PL v)[j]?) →
        ∃ (pi ti p q : ℕ) (sym : ParseSymbol), pi∈PS ∧ ti∈TS ∧ pi∈patternSplitNodes (PL v) beta ∧
          NearRunEnd (PL v) pi beta ∧ NearRunEnd (TL v) ti beta ∧
          (PL v)[pi]?=some sym ∧ (TL v)[ti]?=some sym ∧
          (fragmentSpelling ((PL v).take (pi+1))).length=p ∧
          (fragmentSpelling ((TL v).take (ti+1))).length=A.length+q ∧
          0<p ∧ p ≤ P.length ∧ 0<q ∧ q ≤ X.length ∧
          p=q) := by
  obtain ⟨J,T,len,sj,st,jv,tv,vBound,intact,count,align,pCap,tCap,_,_⟩ :=
    CoverageProof.aligned_cover P X A B k v I ops PL TL part sameSize cost pp tp p0 t0 pf tf
  let M := alignedStiffenerMarks P ops v J T
  let pi := fun z : Ix => fragmentOwner (PL v) z.1
  let ti := fun z : Ix => fragmentOwner (TL v) (A.length+z.2)
  let tag := fun i : ℕ => (PL v)[fragmentOwner (PL v) i]?
  let beta := (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X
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

end HInitial

namespace HMixed
open DynApproxIdx.Main PMEdits.Main

namespace PreservedSingle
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

private theorem vletters (P : List ℕ) : (fragmentSpelling (P.map ParseSymbol.letter)).length=P.length := by
  simp [fragmentSpelling,List.flatMap_map,ParseSymbol.spell]

private theorem letter_word (p : List ℕ) (l r : ℕ) (ok : l ≤ r) :
    p=p.take l++frag p l r++p.drop r := by
  have eq := List.take_append_drop (r-l) (p.drop l)
  rw [List.drop_drop,show l+(r-l)=r by omega] at eq
  rw [frag,List.append_assoc,eq,List.take_append_drop]

private theorem cover_location (layer : ℕ → W) (off : ℕ) (pre post : List FragmentPiece) (c : FragmentPiece)
    (h : CoverLocated layer off (pre++c::post)) :
    PieceLocated layer (off+(coverSpelling pre).length) c := by
  induction pre generalizing off with
  | nil => simpa [coverSpelling] using h.1
  | cons f fs ih =>
    simpa [coverSpelling,Nat.add_assoc] using ih _ h.2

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

private theorem last_owner (s : W) (pos : positive s) : fragmentOwner s (vol s-1)=s.length-1 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have sx := pos x (by simp)
    have tail : positive xs := fun y ymem => pos y (List.mem_cons_of_mem _ ymem)
    cases xs with
    | nil => simp only [vc,vn,Nat.add_zero,fragmentOwner,List.length_cons,List.length_nil]; rw [if_pos (by omega)]
    | cons y ys =>
      have sy := tail y (by simp)
      have vp : 0<vol (y::ys) := by simp only [vc]; omega
      have eq : vol (x::y::ys)-1-x.spell.length=vol (y::ys)-1 := by rw [vc]; omega
      have far : ¬vol (x::y::ys)-1<x.spell.length := by rw [vc]; omega
      rw [fragmentOwner,if_neg far,eq,ih tail]; simp; omega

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

private theorem extreme_gaps {s : W} (pos : positive s) (base n : ℕ) (non : 0<n)
    (M : Finset ℕ) {l r : ℕ} (low : fragmentOwner s base ≤ l) (high : r ≤ fragmentOwner s (base+(n-1)))
    (ord : l ≤ r) (between : ∀ i∈M, l ≤ i ∧ i ≤ r) :
    l-fragmentOwner s base ≤ ((fragmentHat s base n) \ M).card ∧
    fragmentOwner s (base+(n-1))-r ≤ ((fragmentHat s base n) \ M).card := by
  rw [hat_interval s pos base n non]
  let first:=fragmentOwner s base
  let last:=fragmentOwner s (base+(n-1))
  have L : Finset.Ico first l ⊆ Finset.Icc first last \ M := by
    intro j h
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨a,b.le.trans (ord.trans high)⟩,fun m => (Nat.not_le_of_lt b) (between j m).1⟩
  have R : Finset.Ioc r last ⊆ Finset.Icc first last \ M := by
    intro j h
    obtain ⟨a,b⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨low.trans (ord.trans a.le),b⟩,fun m => (Nat.not_le_of_lt a) (between j m).2⟩
  exact ⟨by simpa [Nat.card_Ico] using Finset.card_le_card L,by simpa [Nat.card_Ioc] using Finset.card_le_card R⟩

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

private theorem extremes (M : Finset Ix) (non : M.Nonempty) : ∃ a∈M, ∃ b∈M, ∀ z∈M, a.1 ≤ z.1 ∧ z.1 ≤ b.1 := by
  let keys:=M.image Prod.fst
  have live : keys.Nonempty := non.image _
  obtain ⟨a,ma,lo⟩ := Finset.mem_image.mp (Finset.min'_mem keys live)
  obtain ⟨b,mb,hi⟩ := Finset.mem_image.mp (Finset.max'_mem keys live)
  refine ⟨a,ma,b,mb,?_⟩
  intro z zm
  have m : z.1∈keys := Finset.mem_image.mpr ⟨z,zm,rfl⟩
  exact ⟨lo ▸ Finset.min'_le keys _ m,hi ▸ Finset.le_max' keys _ m⟩

private theorem owner_at (p b : W) (x : ParseSymbol) (t : ℕ) (low : vol p ≤ t)
    (high : t < vol p+x.spell.length) : fragmentOwner (p++x::b) t=p.length := by
  induction p generalizing t with
  | nil => simpa [fragmentOwner] using high
  | cons y ys ih =>
    simp only [vc] at low high
    rw [List.cons_append,fragmentOwner,if_neg (by omega)]
    rw [ih _ (by omega) (by omega)]
    simp [Nat.add_comm]

private theorem proper_interval (m k : ℕ) (I : List Ix) (f : ℕ → ℕ → ℕ) (v : ℕ)
    (part : IsBMRDOutput k m f I v) (hk : 0<k) (u : Ix) (mem : u∈I) : ilen u < m := by
  have total := part.1.2.length_eq
  change (I.flatMap _).length=(List.range m).length at total
  have eq : (I.map ilen).sum=m := by
    change (I.map (fun x : Ix => x.2-x.1)).sum=m
    simpa using total
  obtain ⟨pre,tail,shape⟩ := List.mem_iff_append.mp mem
  have bound := part.2.1
  rw [shape] at eq bound
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_append,List.length_cons] at eq bound
  have rest : pre++tail≠[] := by intro nil; obtain ⟨p,t⟩ := List.append_eq_nil_iff.mp nil; simp [p,t] at bound; omega
  obtain ⟨z,zs,zshape⟩ := List.exists_cons_of_ne_nil rest
  have zm : z∈pre++tail := by rw [zshape]; simp
  have inz : z∈I := by
    rw [shape]
    exact (List.mem_append.mp zm).elim (fun h => List.mem_append_left (u::tail) h) (fun h => List.mem_append_right pre (List.mem_cons_of_mem u h))
  have zp := (part.1.1 z inz).1
  have less : 0 < ilen z := by unfold ilen; omega
  have rest_sum : (pre.map ilen).sum+(tail.map ilen).sum=(ilen z)+(zs.map ilen).sum := by
    change _ = ((z::zs).map ilen).sum
    rw [←zshape,List.map_append,List.sum_append]
  omega

private theorem in_offset (v : ℕ) (pre post : List FragmentPiece) (c : FragmentPiece) (lev : c.level=v)
    (alive : 0<vol c.tokens) : (coverSpelling pre).length∈dominatingOffsets v (pre++c::post) := by
  induction pre with
  | nil =>
    change 0∈dominatingOffsets v (c::post)
    rw [dominatingOffsets,if_pos lev]
    exact Finset.mem_union_left _ (Finset.mem_range.mpr alive)
  | cons p ps ih =>
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨_,ih,by simp [coverSpelling]⟩

private theorem tied_symbol (P : List ℕ) (v : ℕ) (ops : List FragmentPass) (PL : ℕ → W)
    (p0 : PL 0=P.map ParseSymbol.letter) (pp : CompressionPath PL 0 ops) (positiveW : positive (PL v))
    (J T : List Ix) (u : Ix) (inJ : u∈J) (low : u.1<u.2) (high : u.2 ≤ P.length) (proper : ilen u<P.length)
    (top : patternLevelOracle P ops u.1 u.2=v) :
    ∃ z∈alignedStiffenerMarks P ops v J T, ∃ sym : ParseSymbol,
      (PL v)[fragmentOwner (PL v) z.1]?=some sym ∧ 0<sym.spell.length ∧ sym.spell.length<P.length := by
  let s := (frag P u.1 u.2).map ParseSymbol.letter
  have slen : s.length=ilen u := by simp [s,frag,ilen]; omega
  have level : fragmentLevel s ops=v := by simpa [s,patternLevelOracle,layerSlice,frag] using top
  have ne : s≠[] := by intro nil; rw [nil,List.length_nil] at slen; unfold ilen at slen; omega
  obtain ⟨c,cm,cv⟩ := ((monotone_fragment_levels s [] [] ops).2 0).2 ne
  have atV : c.level=v := by simpa only [level,Nat.zero_add] using cv
  obtain ⟨pre,tail,shape⟩ := List.mem_iff_append.mp cm
  obtain ⟨spell,valid⟩ := context_insensitive_fragment_cover 0 s ops
  have raw : PL 0=(P.take u.1).map ParseSymbol.letter++s++(P.drop u.2).map ParseSymbol.letter := by
    rw [p0]; simpa only [s,List.map_append] using congrArg (List.map ParseSymbol.letter) (letter_word P u.1 u.2 low.le)
  have loc := (valid PL _ _ pp raw).1
  rw [vletters,List.length_take_of_le (low.le.trans high),shape] at loc
  obtain ⟨ar,a,b,ap,off⟩ := cover_location PL u.1 pre tail c loc
  rw [atV] at ap
  change vol a=u.1+(coverSpelling pre).length at off
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ar)
  have row : PL v=a++c.symbol::(List.replicate n c.symbol++b) := by simpa only [FragmentPiece.tokens,en,List.replicate_succ,List.append_assoc,List.cons_append] using ap
  have good : 0<c.symbol.spell.length := positiveW _ (by rw [row];simp)
  have birth : c.symbol.spell.length ≤ vol c.tokens := by simp only [FragmentPiece.tokens,vr,en,Nat.succ_mul];omega
  let d:=(coverSpelling pre).length
  have hd : d∈blockDominatingOffsets P ops v u := by
    change _∈dominatingOffsets v _
    have st : layerSlice (P.map ParseSymbol.letter) u.1 u.2=s := by simp [s,layerSlice,frag]
    rw [st,shape]
    exact in_offset v pre tail c atV (good.trans_le birth)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp inJ
  have get : J.getD i (0,0)=u := (List.getD_eq_getElem _ _ hi).trans eq
  let z : Ix := (u.1+d,(T.getD i (0,0)).1+d)
  have marked : z∈alignedStiffenerMarks P ops v J T := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_range.mpr hi,?_⟩
    change z∈(blockDominatingOffsets _ _ _ (J.getD i (0,0))).image _
    rw [get]; exact Finset.mem_image.mpr ⟨d,hd,rfl⟩
  refine ⟨z,marked,c.symbol,?_,good,?_⟩
  · change (PL v)[fragmentOwner (PL v) (u.1+d)]?=_
    rw [row,owner_at a _ c.symbol _ (by omega) (by omega)]
    simp
  · have eq := congrArg List.length spell
    rw [shape] at eq
    have spellSize : vol s=ilen u := by change (fragmentSpelling _).length=_; rw [vletters]; simpa [s] using slen
    change (coverSpelling (pre++c::tail)).length=vol s at eq
    rw [spellSize] at eq
    simp only [coverSpelling,List.flatMap_append,List.flatMap_cons,List.length_append] at eq
    change _+(vol c.tokens+_)=ilen u at eq
    omega

private theorem larger_candidate {s : W} {i a b : ℕ} (h : i∈patternSplitNodes s a) (ab : a ≤ b) : i∈patternSplitNodes s b := by
  obtain ⟨bound,e,edge,left,right⟩ := (splits_spec _ _ _).mp h
  exact (splits_spec _ _ _).mpr ⟨bound,e,edge,by omega,by omega⟩

private theorem larger_end {s : W} {i a b : ℕ} (h : NearRunEnd s i a) (ab : a ≤ b) : NearRunEnd s i b := by
  obtain ⟨e,low,hi,mem,same⟩ := h
  exact ⟨e,low,by omega,mem,same⟩

private theorem single_certs (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (sameSize : X.length=P.length) (cost : HammingSumset729.Approximation.distance P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X < alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+HammingSumset729.Approximation.distance P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      HammingDominatingMarks P X A (PL v) (TL v) PS TS (alignedStiffenerMarks P ops v J T) ((I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X) ∧
      PS.Nonempty ∧ TS.Nonempty ∧
      (HammingRunSplit P X A (PL v) (TL v) PS TS alpha ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, (PL v)[i]?=some x) ∧ (∀ i∈TS, (TL v)[i]?=some x) ∧
          SingleSymbolHatEnds (TL v) A.length X.length alpha x) := by
  obtain ⟨J,T,len,sj,st,jv,tv,vBound,⟨u,um,ui,ulev⟩,count,align,pImg,tImg,sound,sorted,pCap,tCap,distinctCase⟩ :=
    HInitial.hmarked P X A B k v I ops PL TL part sameSize cost pp tp p0 t0 pf tf
  let M := alignedStiffenerMarks P ops v J T
  let pi := fun z : Ix => fragmentOwner (PL v) z.1
  let ti := fun z : Ix => fragmentOwner (TL v) (A.length+z.2)
  let PS := alignedDominants P ops (PL v) v 0 J
  let TS := alignedDominants X ops (TL v) v A.length T
  let beta := (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X
  change PS=M.image pi at pImg
  change TS=M.image ti at tImg
  have ppos := positive_layer PL ops v P pp p0 vBound
  have tpos := positive_layer TL ops v (A++X++B) tp t0 vBound
  obtain ⟨z,zm,x,seed,good,short⟩ := tied_symbol P v ops PL p0 pp ppos J T u um (sj.1 _ um) (jv _ um) (proper_interval _ _ _ _ _ part hk u ui) ulev
  have pIn (z : Ix) (m : z∈M) : pi z∈PS := pImg ▸ Finset.mem_image.mpr ⟨z,m,rfl⟩
  have tIn (z : Ix) (m : z∈M) : ti z∈TS := tImg ▸ Finset.mem_image.mpr ⟨z,m,rfl⟩
  refine ⟨J,T,len,sj,st,jv,tv,count,align,⟨⟨z,zm⟩,pImg,tImg,sound,sorted,pCap,tCap⟩,⟨_,pIn z zm⟩,⟨_,tIn z zm⟩,?_⟩
  by_cases answer : HammingRunSplit P X A (PL v) (TL v) PS TS alpha
  · exact Or.inl answer
  right
  have puniform (i : ℕ) (im : i∈PS) : (PL v)[i]?=some x := by
    by_contra miss
    have different : (PL v)[i]?≠(PL v)[pi z]? := fun h => miss (h.trans seed)
    obtain ⟨p,t,a,b,s,pm,tm,inc,_pr,tr,ph,th,pEnd,tEnd,ap,ac,bp,bc,cut⟩ := distinctCase ⟨i,im,pi z,pIn z zm,different⟩
    exact answer ⟨p,t,a,b,s,pm,tm,larger_candidate inc radius.le,Or.inr (larger_end tr radius.le),ph,th,pEnd,tEnd,ap,ac,bp,bc,cut⟩
  have tuniform (i : ℕ) (im : i∈TS) : (TL v)[i]?=some x := by
    rw [tImg] at im
    obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp im
    obtain ⟨y,_,_,_,_,_,_,py,ty,_,_,_⟩ := sound n nm
    have eq : some y=some x := py.symm.trans (puniform _ (pIn n nm))
    exact ty.trans eq
  refine ⟨x,good,short,puniform,tuniform,?_⟩
  obtain ⟨a,ma,b,mb,edges⟩ := extremes M ⟨z,zm⟩
  have prange (i : ℕ) (m : i∈PS) : pi a ≤ i ∧ i ≤ pi b := by
    rw [pImg] at m
    obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp m
    exact ⟨owner_mono _ (edges n nm).1,owner_mono _ (edges n nm).2⟩
  have trange (i : ℕ) (m : i∈TS) : ti a ≤ i ∧ i ≤ ti b := by
    rw [tImg] at m
    obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp m
    exact ⟨owner_mono _ (Nat.add_le_add_left (sorted a ma n nm (edges n nm).1) _),
      owner_mono _ (Nat.add_le_add_left (sorted n nm b mb (edges n nm).2) _)⟩
  obtain ⟨_,p,q,aup,apm,auq,aqm,_,_,_,_,_⟩ := sound a ma
  obtain ⟨_,p',q',bup,bpm,buq,bqm,_,_,_,_,_⟩ := sound b mb
  have posP : 0<P.length := by omega
  have posX : 0<X.length := by omega
  have nearP := extreme_gaps ppos 0 P.length posP PS (l:=pi a) (r:=pi b)
    (by simpa only [Nat.zero_add] using owner_mono (PL v) (show 0 ≤ a.1 by omega))
    (by simpa only [Nat.zero_add] using owner_mono (PL v) (show b.1 ≤ P.length-1 by omega))
    (prange _ (pIn a ma)).2 prange
  have nearT := extreme_gaps tpos A.length X.length posX TS (l:=ti a) (r:=ti b)
    (owner_mono _ (by omega : A.length ≤ A.length+a.2))
    (owner_mono _ (by omega : A.length+b.2 ≤ A.length+(X.length-1))) (trange _ (tIn a ma)).2 trange
  have plen : vol (PL v)=P.length := by
    have eq := congrArg List.length (path_spelling PL 0 v ops pp vBound)
    simpa only [Nat.zero_add,p0,vletters] using eq
  have pend : fragmentOwner (PL v) (0+(P.length-1))=(PL v).length-1 := by rw [Nat.zero_add,←plen,last_owner _ ppos]
  rw [owner_zero _ ppos,Nat.sub_zero,pend] at nearP
  have aidx : pi a<(PL v).length := (List.getElem?_eq_some_iff.mp (puniform _ (pIn a ma))).choose
  have bidx : pi b<(PL v).length := (List.getElem?_eq_some_iff.mp (puniform _ (pIn b mb))).choose
  have pca : pi a∈patternSplitNodes (PL v) alpha :=
    (splits_spec _ _ _).mpr ⟨aidx,0,Or.inl rfl,by omega,by have h:=nearP.1.trans pCap; omega⟩
  have pcb : pi b∈patternSplitNodes (PL v) alpha := by
    let n:=(PL v).length-1
    have inside : n<(PL v).length := by dsimp [n]; omega
    have next : (PL v)[n+1]?=none := List.getElem?_eq_none_iff.mpr (by dsimp [n]; omega)
    have edge : (PL v)[n]?≠(PL v)[n+1]? := by rw [next,List.getElem?_eq_getElem inside]; exact Option.some_ne_none _
    have gap := nearP.2.trans pCap
    exact (splits_spec _ _ _).mpr ⟨bidx,n,Or.inr ⟨inside,edge⟩,by dsimp [n]; omega,by dsimp [n];omega⟩
  have no_anchor (z : Ix) (m : z∈M) (cand : pi z∈patternSplitNodes (PL v) alpha) : ¬ RunBoundaryAnchor (TL v) (ti z) alpha := by
    intro anchor
    obtain ⟨sym,p,q,up,hp,uq,hq,ps,ts,pe,te,cut⟩ := sound z m
    exact answer ⟨pi z,ti z,p,q,sym,pIn z m,tIn z m,cand,anchor,ps,ts,pe,te,by omega,hp,by omega,hq,cut⟩
  let L:=fragmentOwner (TL v) A.length
  let R:=fragmentOwner (TL v) (A.length+(X.length-1))
  have gL : ti a-L < alpha := lt_of_le_of_lt (nearT.1.trans tCap) radius
  have gR : R-ti b < alpha := lt_of_le_of_lt (nearT.2.trans tCap) radius
  have lo : L ≤ ti a := owner_mono _ (by omega : A.length ≤ A.length+a.2)
  have hi : ti b ≤ R := owner_mono _ (by omega : A.length+b.2 ≤ A.length+(X.length-1))
  have lr : L ≤ R := owner_mono _ (by omega : A.length ≤ A.length+(X.length-1))
  have left := buffer (TL v) (ti a) alpha x (tuniform _ (tIn a ma)) (no_anchor a ma pca)
  have right := buffer (TL v) (ti b) alpha x (tuniform _ (tIn b mb)) (no_anchor b mb pcb)
  change (TL v)[R+1]?=some x ∧ ((∀ i, L ≤ i → i ≤ R → (TL v)[i]?=some x) ∨ _)
  refine ⟨right (R+1) (by omega) (by omega),?_⟩
  by_cases long : alpha ≤ R-L+1
  · right
    refine ⟨long,?_⟩
    intro j jlt
    exact ⟨left (L+j) (by omega) (by omega),right (R-j) (by omega) (by omega)⟩
  · left
    intro i li ir
    exact left i (by omega) (by omega)

end PreservedSingle

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private abbrev vol (s : W) := (fragmentSpelling s).length
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by simp [vol,fragmentSpelling]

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

private theorem repeated_window (pre Q post : List ℕ) (n i m : ℕ)
    (cap : i+m ≤ (List.replicate n Q).flatten.length) :
    let T:=pre++(List.replicate (n+1) Q).flatten++post
    frag T (pre.length+i+Q.length) (pre.length+i+m+Q.length)=frag T (pre.length+i) (pre.length+i+m) := by
  let center:=(List.replicate n Q).flatten
  let T:=pre++(List.replicate (n+1) Q).flatten++post
  have front : T=pre++center++(Q++post) := by simp [T,center,List.replicate_succ',List.append_assoc]
  have after : T=(pre++Q)++center++post := by simp [T,center,List.replicate_succ,List.append_assoc]
  change frag T _ _=frag T _ _
  conv_lhs => rw [after]
  conv_rhs => rw [front]
  have gap1 : pre.length+i+m+Q.length-(pre.length+i+Q.length)=m := by omega
  have gap0 : pre.length+i+m-(pre.length+i)=m := by omega
  have start : pre.length+i+Q.length=(pre++Q).length+i := by simp; omega
  rw [frag,frag,gap1,gap0,start,cut_word _ _ _ _ _ cap,cut_word _ _ _ _ _ cap]

private theorem tokens_uniform (w : W) (l len : ℕ) (x : ParseSymbol) (endpos : l+len ≤ w.length)
    (all : ∀ i, l ≤ i → i<l+len → w[i]?=some x) :
    (w.drop l).take len=List.replicate len x := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have ix : l+j<w.length := by simp at hj;omega
  have tag := all (l+j) (by omega) (by simp at hj;omega)
  simpa only [List.getElem_take,List.getElem_drop,List.getElem_replicate] using (List.getElem?_eq_some_iff.mp tag).choose_spec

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

private theorem positive_layer (L : ℕ → W) (ops : List FragmentPass) (v : ℕ) (p : List ℕ)
    (h : CompressionPath L 0 ops) (base : L 0=p.map ParseSymbol.letter) (reach : v ≤ ops.length) :
    positive (L v) := by
  have h0 : positive (L 0) := by
    intro x hx; rw [base] at hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ 0
  simpa using layer_pos L 0 v ops h h0 reach

private theorem tag_at (w : W) (l : ℕ) (x : ParseSymbol) (hit : w[l]?=some x) :
    w.take (l+1)=w.take l++[x] := by simp [List.take_add_one,hit]

private theorem mixed_geometry (w : W) (A X B : List ℕ) (x : ParseSymbol) (alpha : ℕ) (large : 1<alpha)
    (spell : fragmentSpelling w=A++X++B)
    (next : w[fragmentOwner w (A.length+(X.length-1))+1]?=some x)
    (mixed : ∃ i, fragmentOwner w A.length ≤ i ∧ i ≤ fragmentOwner w (A.length+(X.length-1)) ∧ w[i]?≠some x)
    (ends : ∀ j<alpha, w[fragmentOwner w A.length+j]?=some x ∧ w[fragmentOwner w (A.length+(X.length-1))-j]?=some x) :
    ∃ (front core back : W) (d t : ℕ),
      w=front++x::(core++x::x::back) ∧ A.length=vol front+d ∧ d<x.spell.length ∧ 0<t ∧ t ≤ x.spell.length ∧
      X=x.spell.drop d++fragmentSpelling core++x.spell.take t ∧
      A.length+X.length=vol front+x.spell.length+vol core+t ∧
      (∃ (r : ℕ) (y : ParseSymbol) (s : W), alpha-1 ≤ r ∧ y≠x ∧ core=List.replicate r x++y::s) ∧
      (∃ (r : ℕ) (y : ParseSymbol) (s : W), alpha-1 ≤ r ∧ y≠x ∧ core=s++y::List.replicate r x) := by
  let l:=fragmentOwner w A.length
  let r:=fragmentOwner w (A.length+(X.length-1))
  obtain ⟨i,il,ir,miss⟩ := mixed
  change l ≤ i at il
  change i ≤ r at ir
  have tags := ends 0 (by omega)
  change w[l+0]?=some x ∧ w[r-0]?=some x at tags
  simp only [Nat.add_zero,Nat.sub_zero] at tags
  have before : l < i := by
    by_contra h
    have e : l=i := by omega
    exact miss (e ▸ tags.1)
  have after : i < r := by
    by_contra h
    have e : r=i := by omega
    exact miss (e ▸ tags.2)
  have positiveX : 0<X.length := by
    by_contra h
    have e : X.length=0 := by omega
    have eq : r=l := by simp [r,l,e]
    omega
  have room : A.length+X.length ≤ vol w := by simp [vol,spell]
  have lb := raw_bounds w A.length (by omega)
  have rb := raw_bounds w (A.length+(X.length-1)) (by omega)
  change vol (w.take l) ≤ A.length ∧ A.length<vol (w.take (l+1)) at lb
  change vol (w.take r) ≤ A.length+(X.length-1) ∧ A.length+(X.length-1)<vol (w.take (r+1)) at rb
  let front:=w.take l
  let core:=(w.drop (l+1)).take (r-(l+1))
  let back:=w.drop (r+2)
  let d:=A.length-vol front
  let t:=A.length+X.length-vol (w.take r)
  have rin : r+1<w.length := (List.getElem?_eq_some_iff.mp next).choose
  have lo : l+1+(r-(l+1))=r := by omega
  have preshape : w.take r=front++x::core := by
    have h := List.take_add (l:=w) (i:=l+1) (j:=r-(l+1))
    rw [lo,tag_at _ _ _ tags.1] at h
    simpa [front,core,List.append_assoc] using h
  have more := tag_at w r x tags.2
  have extra := tag_at w (r+1) x next
  have shape : w=front++x::(core++x::x::back) := by
    calc
      w = w.take (r+2)++back := (List.take_append_drop _ _).symm
      _ = _ := by rw [extra,more,preshape]; simp [List.append_assoc]
  have pshape : vol (w.take r)=vol front+x.spell.length+vol core := by rw [preshape]; simp; omega
  have pplus : vol (w.take (r+1))=vol (w.take r)+x.spell.length := by rw [more]; simp
  have lplus : vol (w.take (l+1))=vol front+x.spell.length := by rw [tag_at _ _ _ tags.1]; simp [front]
  change vol front ≤ A.length ∧ _ at lb
  have doff : A.length=vol front+d := by dsimp [d];omega
  have dsmall : d<x.spell.length := by omega
  have toff : A.length+X.length=vol front+x.spell.length+vol core+t := by dsimp [t];omega
  have tpos : 0<t := by omega
  have tsmall : t ≤ x.spell.length := by omega
  have words : A++X++B=fragmentSpelling front++(x.spell++(fragmentSpelling core++(x.spell++(x.spell++fragmentSpelling back)))) := by
    rw [←spell]; conv_lhs => rw [shape]
    simp [fragmentSpelling]
  let preword := fragmentSpelling front++x.spell.take d
  let center := x.spell.drop d++fragmentSpelling core++x.spell.take t
  let suffix := x.spell.drop t++x.spell++fragmentSpelling back
  have plen : preword.length=A.length := by simp [preword,List.length_take,vol] at *;omega
  have clen : center.length=X.length := by
    change (x.spell.drop d++fragmentSpelling core++x.spell.take t).length=_
    simp only [List.length_append,List.length_drop,List.length_take,Nat.min_eq_left tsmall]
    change _+vol core+_=_
    omega
  have full : A++X++B=preword++center++suffix := by
    rw [words]; dsimp [preword,center,suffix]
    simp only [List.append_assoc]
    rw [←List.append_assoc (x.spell.take d),List.take_append_drop,
      ←List.append_assoc (x.spell.take t),List.take_append_drop]
  have actual : X=center := by
    have eq := congrArg (fun w : List ℕ => (w.drop A.length).take X.length) full
    change ((A++X++B).drop A.length).take X.length=((preword++center++suffix).drop A.length).take X.length at eq
    conv_lhs at eq => rw [List.append_assoc,List.drop_left,List.take_left]
    conv_rhs at eq => rw [←plen,←clen,List.append_assoc,List.drop_left,List.take_left]
    exact eq
  have corelen : core.length=r-(l+1) := by simp [core];omega
  have itag (j : ℕ) (hj : j<core.length) : core[j]?=w[l+1+j]? := by
    have jj : j<r-(l+1) := corelen ▸ hj
    rw [show core=(w.drop (l+1)).take (r-(l+1)) by rfl,List.getElem?_take_of_lt jj,List.getElem?_drop]
  let idx:=i-(l+1)
  have idxok : idx<core.length := by dsimp [idx];omega
  have mb : core[idx]≠x := by
    intro eq; apply miss
    have ih := itag idx idxok
    rw [List.getElem?_eq_getElem idxok,eq] at ih
    simpa [idx,show l+1+(i-(l+1))=i by omega] using ih.symm
  have exists_bad : ∃ z∈core,z≠x := ⟨_,List.getElem_mem idxok,mb⟩
  have find_first (s : W) (bad : ∃ z∈s,z≠x) : ∃ (n : ℕ) (y : ParseSymbol) (tail : W), y≠x ∧ s=List.replicate n x++y::tail := by
    induction s with
    | nil => simp at bad
    | cons h tail ih =>
      by_cases hx : h=x
      · obtain ⟨z,mem,ne⟩ := bad
        obtain ⟨n,y,rest,neq,form⟩ := ih ⟨z,(List.mem_cons.mp mem).resolve_left (by rintro rfl; exact ne hx),ne⟩
        exact ⟨n+1,y,rest,neq,by rw [hx,form,List.replicate_succ,List.cons_append]⟩
      · exact ⟨0,h,tail,hx,rfl⟩
  obtain ⟨p,y,ys,ybad,pform⟩ := find_first core exists_bad
  have ptag : core[p]?=some y := by rw [pform]; simp
  have pok : p<core.length := (List.getElem?_eq_some_iff.mp ptag).choose
  have enoughp : alpha-1 ≤ p := by
    by_contra h
    have same := (ends (p+1) (by omega)).1
    change w[l+(p+1)]?=some x at same
    have pt := (itag p pok).symm.trans ptag
    rw [show l+1+p=l+(p+1) by omega,same] at pt
    exact ybad (Option.some.inj pt.symm)
  obtain ⟨q,z,zs,zbad,qform⟩ := find_first core.reverse (by simpa using exists_bad)
  have last : core=zs.reverse++z::List.replicate q x := by
    have eq := congrArg List.reverse qform
    simpa [List.reverse_append,List.reverse_replicate,List.append_assoc] using eq
  have qtag : core[zs.length]?=some z := by rw [last,show zs.length=zs.reverse.length by simp];simp
  have qok : zs.length<core.length := (List.getElem?_eq_some_iff.mp qtag).choose
  have tail_len := congrArg List.length last
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_replicate] at tail_len
  have enoughq : alpha-1 ≤ q := by
    by_contra h
    have same := (ends (q+1) (by omega)).2
    change w[r-(q+1)]?=some x at same
    have pt := (itag _ qok).symm.trans qtag
    rw [show l+1+zs.length=r-(q+1) by omega,same] at pt
    exact zbad (Option.some.inj pt.symm)
  exact ⟨front,core,back,d,t,shape,doff,dsmall,tpos,tsmall,actual,toff,⟨p,y,ys,enoughp,ybad,pform⟩,⟨q,z,zs.reverse,enoughq,zbad,last⟩⟩
private theorem uniform_shift (w : W) (a n : ℕ) (x : ParseSymbol) (nn : 0<n) (limit : a+n ≤ vol w)
    (all : ∀ i, fragmentOwner w a ≤ i → i ≤ fragmentOwner w (a+(n-1)) → w[i]?=some x)
    (after : w[fragmentOwner w (a+(n-1))+1]?=some x) :
    a+n+x.spell.length ≤ vol w ∧
    frag (fragmentSpelling w) (a+x.spell.length) (a+n+x.spell.length)=frag (fragmentSpelling w) a (a+n) := by
  let l:=fragmentOwner w a
  let r:=fragmentOwner w (a+(n-1))
  let times:=r-l+1
  have lr : l ≤ r := owner_mono _ (by omega : a ≤ a+(n-1))
  have rin : r+1<w.length := (List.getElem?_eq_some_iff.mp after).choose
  have atRight : l+times=r+1 := by omega
  have cap : l+(times+1) ≤ w.length := by omega
  have each (i : ℕ) (low : l ≤ i) (hi : i<l+(times+1)) : w[i]?=some x := by
    by_cases n : i=r+1
    · exact n ▸ after
    · exact all _ low (by omega)
  have run := tokens_uniform w l (times+1) x cap each
  have run0 := tokens_uniform w l times x (by omega) (fun i low hi => all i low (by omega))
  let head:=w.take l
  let tail:=w.drop (l+(times+1))
  let preWord:=fragmentSpelling head
  let suffix:=fragmentSpelling tail
  have shape : w=head++List.replicate (times+1) x++tail := by
    change w=w.take l++List.replicate (times+1) x++w.drop (l+(times+1))
    rw [←run,←List.take_add,List.take_append_drop]
  have prefix_end : w.take (r+1)=head++List.replicate times x := by rw [←atRight,List.take_add,run0]
  have left := (raw_bounds w a (by omega)).1
  have right := (raw_bounds w (a+(n-1)) (by omega)).2
  change vol head ≤ a at left
  change a+(n-1)<vol (w.take (r+1)) at right
  rw [prefix_end,va,vr] at right
  have hspan : a+n ≤ preWord.length+times*x.spell.length := by change _ ≤ vol head+_; omega
  have delta : preWord.length+(a-preWord.length)=a := by change vol head+(a-vol head)=a; omega
  have words : fragmentSpelling w=preWord++(List.replicate (times+1) x.spell).flatten++suffix := by
    conv_lhs => rw [shape]
    simp [preWord,suffix,fragmentSpelling,List.flatMap_replicate]
  have capacity : a-preWord.length+n ≤ (List.replicate times x.spell).flatten.length := by simp; omega
  have shift := repeated_window preWord x.spell suffix times (a-preWord.length) n capacity
  dsimp only at shift
  rw [delta,←words] at shift
  refine ⟨?_,shift⟩
  change _ ≤ (fragmentSpelling w).length
  rw [words]; simp only [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate_nat,Nat.succ_mul];omega

private theorem uniform_certs (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (sameSize : X.length=P.length) (cost : HammingSumset729.Approximation.distance P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X < alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+HammingSumset729.Approximation.distance P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      let text := A++X++B
      HammingDominatingMarks P X A (PL v) (TL v) PS TS (alignedStiffenerMarks P ops v J T) ((I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X) ∧
      (HammingRunSplit P X A (PL v) (TL v) PS TS alpha ∨
        (∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          frag text start (start+X.length)=X ∧ start∈OccH k P text) ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, (PL v)[i]?=some x) ∧ (∀ i∈TS, (TL v)[i]?=some x) ∧
          let first:=fragmentOwner (TL v) A.length
          let last:=fragmentOwner (TL v) (A.length+(X.length-1))
          (TL v)[last+1]?=some x ∧ (∃ i, first ≤ i ∧ i ≤ last ∧ (TL v)[i]?≠some x) ∧
          alpha ≤ last-first+1 ∧ ∀ j<alpha, (TL v)[first+j]?=some x ∧ (TL v)[last-j]?=some x) := by
  obtain ⟨J,T,len,sj,st,jv,tv,count,align,cert,_ps,ts,res⟩ :=
    PreservedSingle.single_certs P X A B k v alpha I ops PL TL part hk sameSize cost pp tp p0 t0 pf tf radius
  refine ⟨J,T,len,sj,st,jv,tv,count,align,cert,?_⟩
  rcases res with answer | ⟨x,positive,short,pu,tu,next,rest⟩
  · exact Or.inl answer
  right
  let w:=TL v
  let text:=A++X++B
  let first:=fragmentOwner w A.length
  let last:=fragmentOwner w (A.length+(X.length-1))
  by_cases all : ∀ i, first ≤ i → i ≤ last → w[i]?=some x
  · left
    have boundv : v ≤ ops.length := by
      have a := part.2.2.1 0 (by omega)
      rw [←a]; exact depth_le _ _
    have spelled : fragmentSpelling w=text := by
      have path := path_spelling TL 0 v ops tp boundv
      rw [Nat.zero_add,t0] at path
      simpa [w,text,fragmentSpelling,List.flatMap_map,Function.comp_def,ParseSymbol.spell] using path
    have positiveX : 0<X.length := by
      obtain ⟨i,im⟩ := ts
      obtain ⟨t,tin,_⟩ := Finset.mem_biUnion.mp im
      have mem : t∈T := List.mem_toFinset.mp tin
      have l := st.1 _ mem
      have h := tv _ mem
      omega
    have room : A.length+X.length ≤ vol w := by change _ ≤ (fragmentSpelling w).length; rw [spelled]; simp [text]
    obtain ⟨avail,equal⟩ := uniform_shift w A.length X.length x positiveX room all next
    change _ ≤ (fragmentSpelling w).length at avail
    rw [spelled] at avail equal
    have original : frag text A.length (A.length+X.length)=X := by simp [text,frag,List.append_assoc]
    let dest:=A.length+x.spell.length
    have eq : frag text dest (dest+X.length)=X := by
      rw [show dest+X.length=A.length+X.length+x.spell.length by dsimp [dest];omega,equal,original]
    have fit : dest+X.length ≤ text.length := by dsimp [dest];omega
    exact ⟨dest,by dsimp [dest];omega,by dsimp [dest];omega,fit,eq,
      by
        change dest+P.length ≤ text.length ∧ HammingSumset729.Approximation.distance P (frag text dest (dest+P.length)) ≤ k
        rw [←sameSize]; exact ⟨fit,by rw [eq]; exact cost⟩⟩
  · right
    push Not at all
    rcases rest with yes | ends
    · obtain ⟨j,valid,bound,miss⟩ := all
      exact False.elim (miss (yes j valid bound))
    · exact ⟨x,positive,short,pu,tu,next,all,ends⟩


private theorem hamming_symm (x y : List ℕ) :
    HammingSumset729.Approximation.distance x y=HammingSumset729.Approximation.distance y x := by
  induction x generalizing y with
  | nil => simp [HammingSumset729.Approximation.distance]
  | cons a xs ih =>
    cases y with
    | nil => simp [HammingSumset729.Approximation.distance]
    | cons b ys =>
      have tail := ih ys
      by_cases eq : a=b <;> simp [HammingSumset729.Approximation.distance,eq,Ne.symm] at tail ⊢ <;> omega

private theorem period_length (Q : List ℕ) (n : ℕ) : (qpow Q n).length=n*Q.length := by simp [qpow]
private theorem power_add (Q : List ℕ) (a b : ℕ) : qpow Q (a+b)=qpow Q a++qpow Q b := by simp only [qpow,List.replicate_add,List.flatten_append]
private theorem smaller_suffix (Q : List ℕ) {a b : ℕ} (low : a ≤ b) : qpow Q a <:+ qpow Q b := by
  refine ⟨qpow Q (b-a),?_⟩
  rw [←power_add,show b-a+a=b by omega]
private theorem smaller_prefix (Q : List ℕ) {a b : ℕ} (low : a ≤ b) : qpow Q a <+: qpow Q b := by
  refine ⟨qpow Q (b-a),?_⟩
  rw [←power_add,show a+(b-a)=b by omega]
private theorem frag_split (W : List ℕ) (i j k : ℕ) (lo : i ≤ j) (hi : j ≤ k) :
    frag W i k = frag W i j++frag W j k := by
  have eq := List.take_add (l:=W.drop i) (i:=j-i) (j:=k-j)
  simpa only [frag,show j-i+(k-j)=k-i by omega,List.drop_drop,show i+(j-i)=j by omega] using eq

private theorem suffix_period_shift (A X B Q : List ℕ) (x : ParseSymbol) (a t : ℕ) (front base back : W)
    (apos : 0<a) (power : x.spell=qpow Q a) (tsmall : t ≤ x.spell.length) (qfit : Q.length ≤ X.length)
    (spelled : A++X++B=fragmentSpelling (front++x::((base++[x])++x::x::back)))
    (endpoint : A.length+X.length=vol front+x.spell.length+vol (base++[x])+t) :
    A.length+X.length+Q.length ≤ (A++X++B).length ∧
      frag (A++X++B) (A.length+Q.length) (A.length+X.length+Q.length)=shiftQ X Q.length := by
  let preword:=fragmentSpelling front++x.spell++fragmentSpelling base
  let postword:=fragmentSpelling back
  let text:=A++X++B
  let fin:=A.length+X.length
  let q:=Q.length
  have plen : preword.length=vol front+x.spell.length+vol base := by simp [preword,vol,Nat.add_assoc]
  have xlen : x.spell.length=a*q := by rw [power,period_length]
  have pos : q ≤ a*q := by simpa using Nat.mul_le_mul_right q apos
  have fpos : fin=preword.length+a*q+t := by
    change A.length+X.length=_
    rw [endpoint,plen,va]
    simp only [vc,vn,Nat.add_zero,←xlen];omega
  have body : text=preword++qpow Q (a+a+a)++postword := by
    rw [power_add,power_add,←power]
    simpa [text,preword,postword,fragmentSpelling,List.append_assoc] using spelled
  let n:=a+a+a-1
  have n3 : n+1=a+a+a := by dsimp [n];omega
  have a2 : a+a ≤ n := by dsimp [n];omega
  have span : a*q+a*q ≤ n*q := by simpa [Nat.add_mul] using Nat.mul_le_mul_right q a2
  have bound : fin-q-preword.length+q ≤ (List.replicate n Q).flatten.length := by
    change _ ≤ (qpow Q n).length
    rw [period_length]
    change fin-q-preword.length+q ≤ n*q
    omega
  have shifted := repeated_window preword Q postword n (fin-q-preword.length) q bound
  dsimp only at shifted
  change frag (preword++qpow Q (n+1)++postword) _ _=frag (preword++qpow Q (n+1)++postword) _ _ at shifted
  have st : preword.length+(fin-q-preword.length)=fin-q := by omega
  have plus : fin-q+q=fin := by dsimp [fin,q] at *;omega
  rw [n3,←body,st,plus] at shifted
  have cap : fin+q ≤ text.length := by
    rw [body]
    simp only [List.length_append,period_length,Nat.add_mul]
    change fin+q ≤ preword.length+(a*q+a*q+a*q)+postword.length
    omega
  have tpart (b c : ℕ) (bc : b ≤ c) (ok : c ≤ X.length) :
      frag text (A.length+b) (A.length+c)=frag X b c := by
    change ((A++X++B).drop (A.length+b)).take (A.length+c-(A.length+b))=(X.drop b).take (c-b)
    rw [show A.length+c-(A.length+b)=c-b by omega,cut_word _ _ _ _ _ (by omega)]
  have split := frag_split text (A.length+q) fin (fin+q) (by dsimp [fin,q];omega) (by omega)
  have tail : frag text (fin-q) fin=frag X (X.length-q) X.length := by
    rw [show fin-q=A.length+(X.length-q) by dsimp [fin,q];omega]
    exact tpart _ _ (by omega) le_rfl
  change fin+q ≤ text.length ∧ frag text (A.length+q) (fin+q)=shiftQ X q
  exact ⟨cap,by rw [split,shifted,tail,show frag text (A.length+q) fin=frag X q X.length from tpart _ _ qfit le_rfl];rfl⟩

private theorem layer_spell (w : ℕ → W) (ops : List FragmentPass) (v : ℕ) (S : List ℕ)
    (path : CompressionPath w 0 ops) (base : w 0=S.map ParseSymbol.letter) (boundv : v ≤ ops.length) :
    fragmentSpelling (w v)=S := by
  have full := path_spelling w 0 v ops path boundv
  rw [Nat.zero_add,base] at full
  simpa [fragmentSpelling,List.flatMap_map,Function.comp_def,ParseSymbol.spell] using full

private theorem hmixed (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (sameSize : X.length=P.length) (cost : HammingSumset729.Approximation.distance P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X < alpha) (periods : 4*k<alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+HammingSumset729.Approximation.distance P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let p:=PL v
      let t:=TL v
      let PS:=alignedDominants P ops p v 0 J
      let TS:=alignedDominants X ops t v A.length T
      let text:=A++X++B
      HammingDominatingMarks P X A (PL v) (TL v) PS TS (alignedStiffenerMarks P ops v J T) ((I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X) ∧
      (HammingRunSplit P X A p t PS TS alpha ∨
        (∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          HammingSumset729.Approximation.distance P (frag text start (start+X.length)) ≤ HammingSumset729.Approximation.distance P X ∧ start∈OccH k P text) ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, p[i]?=some x) ∧ (∀ i∈TS, t[i]?=some x) ∧
          let first:=fragmentOwner t A.length
          let last:=fragmentOwner t (A.length+(X.length-1))
          t[last+1]?=some x ∧ alpha ≤ last-first+1 ∧
            (∀ j<alpha, t[first+j]?=some x ∧ t[last-j]?=some x) ∧ NearbyParseDefects P X A p t x k) := by
  obtain ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,rest⟩ :=
    uniform_certs P X A B k v alpha I ops PL TL part hk sameSize cost pp tp p0 t0 pf tf radius
  refine ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,?_⟩
  rcases rest with anchor|⟨start,lo,hi,lim,same,occ⟩|⟨x,positiveX,short,pdom,tdom,next,mixed,span,ends⟩
  · exact Or.inl anchor
  · exact Or.inr (Or.inl ⟨start,lo,hi,lim,by rw [same],occ⟩)
  right
  let p:=PL v
  let t:=TL v
  let text:=A++X++B
  have boundv : v ≤ ops.length := by
    have e := part.2.2.1 0 (by omega)
    rw [←e];exact depth_le _ _
  have spellP : fragmentSpelling p=P := layer_spell PL ops v P pp p0 boundv
  have spellT : fragmentSpelling t=text := layer_spell TL ops v text tp t0 boundv
  have posP := positive_layer PL ops v P pp p0 boundv
  have posT := positive_layer TL ops v text tp t0 boundv
  obtain ⟨front,core,back,d,u,shape,frontLen,dsmall,_,usmall,original,endLen,
    ⟨r,y,ys,rmin,ymiss,lead⟩,⟨s,z,zs,smin,zmiss,trail⟩⟩ :=
    mixed_geometry t A X B x alpha (by omega) spellT next mixed ends
  obtain ⟨Q,a,primitive,apos,power,whole,clipped⟩ :=
    token_periodic_decomposition x (List.length_pos_iff.mp positiveX)
  obtain ⟨pdec,perror⟩ := whole p (fun y m => List.length_pos_iff.mp (posP _ m))
  let Ps:=tokenPeriodicFactors x Q a [] [] 0 p
  change IsQDecomp Q (fragmentSpelling p) Ps at pdec
  rw [spellP] at pdec
  have corePos (z : ParseSymbol) (m : z∈core) : z.spell≠[] := by
    apply List.length_pos_iff.mp
    apply posT
    change z∈t
    rw [shape];simp [m]
  have bad : ∃ f∈core,f≠x := ⟨y,by rw [lead];simp,ymiss⟩
  obtain ⟨i0,n,j0,b,_,_,_,_,xdec,xerror,first,last⟩ := clipped core d u corePos bad
  let Xs:=tokenPeriodicFactors x Q a (qpow Q b++frag Q 0 j0) (frag Q i0 Q.length) n core
  change IsQDecomp Q (x.spell.drop d++fragmentSpelling core++x.spell.take u) Xs at xdec
  rw [←original] at xdec
  have rp : r ≤ r*a := by simpa using Nat.mul_le_mul_left r apos
  have sp : s ≤ s*a := by simpa using Nat.mul_le_mul_left s apos
  have head : qpow Q (4*k) <:+ Xs.headD [] :=
    (smaller_suffix Q (by omega)).trans (first r y ys ymiss lead)
  have tail : qpow Q (4*k) <+: Xs.getLastD [] :=
    (smaller_prefix Q (by omega)).trans (last s z zs zmiss trail)
  by_cases far : IsFar (k*Q.length) Xs Ps
  · left
    have result := lemma_7_5 k hk X P sameSize (by rw [hamming_symm];exact cost) Q primitive Xs Ps xdec pdec head tail far
    rw [hamming_symm (shiftQ X Q.length) P,hamming_symm X P] at result
    have qpos := List.length_pos_iff.mpr primitive.1
    have qfit : Q.length ≤ x.spell.length := by
      rw [power,period_length];simpa using Nat.mul_le_mul_right Q.length apos
    have someR : 0<r := by omega
    have someS : 0<s := by omega
    have xfit : x.spell.length ≤ X.length := by
      have m := congrArg List.length original
      have coreLen : x.spell.length ≤ vol core := by
        rw [lead,va,vr];have h : x.spell.length ≤ r*x.spell.length := by simpa using Nat.mul_le_mul_right x.spell.length someR
        omega
      simp only [List.length_append] at m
      change X.length=(x.spell.drop d).length+vol core+(x.spell.take u).length at m
      omega
    let base:=zs++z::List.replicate (s-1) x
    have baseEq : core=base++[x] := by
      rw [trail,show s=(s-1)+1 by omega,List.replicate_succ']
      simp [base,List.append_assoc]
    have wform : text=fragmentSpelling (front++x::((base++[x])++x::x::back)) := by rw [←spellT,shape,baseEq]
    obtain ⟨cap,raw⟩ := suffix_period_shift A X B Q x a u front base back apos power usmall (qfit.trans xfit) wform (by rwa [←baseEq])
    let start:=A.length+Q.length
    have ff : start+X.length=A.length+X.length+Q.length := by dsimp [start];omega
    have valid : start+X.length ≤ text.length := by rw [ff];exact cap
    have better : HammingSumset729.Approximation.distance P (frag text start (start+X.length)) ≤ HammingSumset729.Approximation.distance P X := by rw [ff];exact raw ▸ result.le
    refine ⟨start,by dsimp [start];omega,by dsimp [start];omega,valid,better,?_⟩
    change start+P.length ≤ text.length ∧ HammingSumset729.Approximation.distance P (frag text start (start+P.length)) ≤ k
    rw [←sameSize]; exact ⟨valid,better.trans cost⟩
  · right
    refine ⟨x,positiveX,short,pdom,tdom,next,span,ends,?_⟩
    unfold IsFar at far
    push Not at far
    obtain ⟨i,j,ipos,ival,iodd,jpos,jval,jodd,near⟩ := far
    have piv : j<Ps.length := by omega
    have tiv : i<Xs.length := by omega
    obtain ⟨pl,py,pr,pshape,pdiff,ptag,ploc,pend⟩ := perror j piv jodd
    obtain ⟨tl,ty,tr,tshape,tdiff,ttag,tloc,tend⟩ := xerror i tiv iodd
    let tpre:=front++x::tl
    let tpost:=tr++x::x::back
    have realShape : t=tpre++ty::tpost := by rw [shape,tshape];simp [tpre,tpost,List.append_assoc]
    have coords : A.length+(x.spell.drop d).length+vol tl=vol tpre := by
      simp only [tpre,va,vc,List.length_drop];omega
    refine ⟨Q,a,Xs,Ps,i,j,pl,pr,tpre,tpost,py,ty,primitive,apos,power,xdec,pdec,head,tail,
      ipos,ival,iodd,jpos,jval,jodd,pshape,realShape,pdiff,tdiff,?_,?_,ploc,pend,?_,?_,near⟩
    · rw [List.getElem?_eq_getElem piv];exact congrArg some ptag
    · rw [List.getElem?_eq_getElem tiv];exact congrArg some ttag
    · change A.length+startPos Xs i=vol tpre
      change startPos Xs i=(x.spell.drop d).length+vol tl at tloc
      rw [tloc,←coords];omega
    · change A.length+endPos Xs i=vol tpre+ty.spell.length
      change endPos Xs i=(x.spell.drop d).length+vol tl+ty.spell.length at tend
      rw [tend,←coords];omega

end HMixed

namespace HNear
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

private theorem mark_drift (P X A : List ℕ) (p t : W) (k : ℕ) (_budget : HammingSumset729.Approximation.distance P X ≤ k)
    (z : Ix) (m : HammingMarkEnds P X A p t z) :
    let pi:=fragmentOwner p z.1
    let ti:=fragmentOwner t (A.length+z.2)
    A.length+wall p (pi+1) ≤ wall t (ti+1)+k ∧ wall t (ti+1) ≤ A.length+wall p (pi+1)+k := by
  obtain ⟨x,a,b,_,pa,_,qb,_,_,pend,tend,split⟩ := m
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
    (x : ParseSymbol) (beta k alpha : ℕ) (hk : HammingSumset729.Approximation.distance P X ≤ k) (radius : beta+13*k+2 ≤ alpha)
    (ppos : positive p) (tpos : positive t) (px : 0<x.spell.length)
    (pu : ∀ i∈PS,p[i]?=some x) (tu : ∀ i∈TS,t[i]?=some x)
    (cert : HammingDominatingMarks P X A p t PS TS M beta) (bad : NearbyParseDefects P X A p t x k) :
    HammingRunSplit P X A p t PS TS alpha := by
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



private theorem hnear (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (sameSize : X.length=P.length) (cost : HammingSumset729.Approximation.distance P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X+13*k+2 ≤ alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+HammingSumset729.Approximation.distance P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let p:=PL v
      let t:=TL v
      let PS:=alignedDominants P ops p v 0 J
      let TS:=alignedDominants X ops t v A.length T
      let text:=A++X++B
      HammingDominatingMarks P X A p t PS TS (alignedStiffenerMarks P ops v J T) ((I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X) ∧
      (HammingRunSplit P X A p t PS TS alpha ∨
        ∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          HammingSumset729.Approximation.distance P (frag text start (start+X.length)) ≤ HammingSumset729.Approximation.distance P X ∧ start∈OccH k P text) := by
  obtain ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,res⟩ :=
    HMixed.hmixed P X A B k v alpha I ops PL TL part hk sameSize cost pp tp p0 t0 pf tf (by omega) (by omega)
  refine ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,?_⟩
  rcases res with ans|found|⟨x,positiveX,_,pu,tu,_,_,_,bad⟩
  · exact Or.inl ans
  · exact Or.inr found
  · have boundv : v ≤ ops.length := by
      have h := part.2.2.1 0 (by omega)
      rw [←h];exact depth_le _ _
    exact Or.inl (nearby_split P X A (PL v) (TL v) _ _ _ x _ k alpha cost radius
      (positive_layer PL ops v P pp p0 boundv) (positive_layer TL ops v (A++X++B) tp t0 boundv) positiveX pu tu marks bad)

end HNear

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
    (data : HammingDominatingMarks P X A p t PS TS M beta) :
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

private theorem hamming_split (P X : List ℕ) (len : X.length=P.length) (a : ℕ) :
    HammingSumset729.Approximation.distance (frag P 0 a) (frag X 0 a)+
      HammingSumset729.Approximation.distance (frag P a P.length) (frag X a X.length)=HammingSumset729.Approximation.distance P X := by
  have eq : (P.take a).length=(X.take a).length := by simp [len]
  have z := List.zip_append (r₁:=P.drop a) (r₂:=X.drop a) eq
  rw [List.take_append_drop,List.take_append_drop] at z
  have f1 : frag P a P.length=P.drop a := by simp [frag]
  have f2 : frag X a X.length=X.drop a := by simp [frag]
  rw [f1,f2]
  simp [frag,HammingSumset729.Approximation.distance,z]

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
      ∀ (X A B : List ℕ) (TL : ℕ → List ParseSymbol), X.length=P.length → HammingSumset729.Approximation.distance P X ≤ k →
        CompressionPath TL 0 ops → TL 0=(A++X++B).map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        let p:=layer v
        let t:=TL v
        let text:=A++X++B
        (∃ (pi ti a b : ℕ) (sym : ParseSymbol),
          pi∈patternSplitNodes p alpha ∧ RunBoundaryAnchor t ti alpha ∧ p[pi]?=some sym ∧ t[ti]?=some sym ∧
          (fragmentSpelling (p.take (pi+1))).length=a ∧ (fragmentSpelling (t.take (ti+1))).length=A.length+b ∧
          0<a ∧ a ≤ P.length ∧ 0<b ∧ b ≤ X.length ∧ a=b ∧
          HammingSumset729.Approximation.distance (frag P 0 a) (frag X 0 b)+
            HammingSumset729.Approximation.distance (frag P a P.length) (frag X b X.length)=HammingSumset729.Approximation.distance P X ∧
          (tokenRunChanges t (localRunLeft t ti reach) ti).card ≤ reach ∧
          (tokenRunChanges t ti (localRunRight t ti reach)).card ≤ reach ∧
          frag X 0 b <:+ (runAnchorWords t ti reach).1 ∧ frag X b X.length <+: (runAnchorWords t ti reach).2) ∨
        ∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          HammingSumset729.Approximation.distance P (frag text start (start+X.length)) ≤ HammingSumset729.Approximation.distance P X ∧ start∈OccH k P text := by
  let lam:=max 1 ops.length
  let slots:=5*k*lam
  let beta:=(slots+k)*(2*ops.length+1)+k
  let alpha:=beta+13*k+2
  let reach:=slots*(2*ops.length+1)+2*beta
  obtain ⟨T,qs,I,v,halt,time,steps,output,part,ni,vlim,runs,count,_⟩ :=
    native_pattern_split P k alpha ops layer hk hm path base finished w width ω
  refine ⟨T,qs,I,v,halt,time,steps,output,part,ni,vlim,runs,count,?_⟩
  intro X A B TL sameSize cost tp t0 tf
  change I.length ≤ slots at ni
  have monot := Nat.mul_le_mul_right (2*ops.length+1) (Nat.add_le_add ni cost)
  have oldcap : (I.length+HammingSumset729.Approximation.distance P X)*(2*ops.length+1)+HammingSumset729.Approximation.distance P X ≤ beta := by dsimp [beta];omega
  obtain ⟨J,U,_,_,_,_,_,_,_,marks,outcome⟩ :=
    HNear.hnear P X A B k v alpha I ops layer TL part hk sameSize cost path tp base t0 finished tf (by dsimp [alpha];omega)
  rcases outcome with anc|next
  · left
    obtain ⟨pi,ti,a,b,sym,_,tm,inP,inT,pTag,tTag,pE,tE,ap,af,bp,bf,cut⟩ := anc
    refine ⟨pi,ti,a,b,sym,inP,inT,pTag,tTag,pE,tE,ap,af,bp,bf,cut,?_,?_⟩
    · rw [←cut]; exact hamming_split P X sameSize a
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
