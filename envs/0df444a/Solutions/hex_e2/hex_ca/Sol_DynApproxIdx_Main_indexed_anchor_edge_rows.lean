-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_anchor_edge_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:24:38.024517+00:00
-- url     : https://prove2.me/submissions/841db81d-c831-43f4-99c9-34ad476dd38d

import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.ClippedAnchor
open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence
private abbrev W:=List ParseSymbol
private abbrev vol (s : W):=(fragmentSpelling s).length
private theorem offset_length (n r : ℕ) : (offsets n r).length ≤ 2*(r+1) := by
  simp [offsets]; omega

private theorem offset_mem (n r j : ℕ) :
    j∈offsets n r ↔ j<n ∧ (j≤r ∨ n ≤ j+r+1) := by
  simp only [offsets,List.mem_append,List.mem_range,List.mem_map]
  constructor
  · rintro (a|⟨b,lim,eq⟩) <;> omega
  · rintro ⟨lim,left|right⟩
    · left; omega
    · by_cases lb : j < min n (r+1)
      · exact Or.inl lb
      · right
        exact ⟨j-(n-min (n-min n (r+1)) (r+1)),by omega,by omega⟩

private def stops (base : ℕ) : Rows → List ℕ
  | [] => []
  | row::rest => (base+row.2)::stops (base+row.2) rest

private theorem stops_shift (l : Rows) (d o : ℕ) :
    stops (d+o) l=(stops o l).map (d+·) := by
  induction l generalizing o with
  | nil => rfl
  | cons x xs ih => simp only [stops,List.map_cons,Nat.add_assoc,ih]

private theorem table_rows (s : W) :
    expand (parseRuns s)=s ∧ (layerRunEnds s).map (·+1)=stops 0 (parseRuns s) ∧
      ∀ row∈parseRuns s, 0<row.2 := by
  induction s with
  | nil => simp [expand,parseRuns,stops,layerRunEnds]
  | cons x xs ih =>
    obtain ⟨de,ends,pos⟩ := ih
    cases h : parseRuns xs with
    | nil =>
      have nil : xs=[] := by simpa [h,expand] using de.symm
      subst xs
      simp [expand,parseRuns,stops,layerRunEnds]
    | cons row rest =>
      obtain ⟨y,n⟩ := row
      have npos : 0<n := pos (y,n) (by simp [h])
      rw [h] at de ends
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt npos)
      have hd : xs.head?=some y := by
        rw [←de];simp [expand,List.replicate_succ]
      have move : (stops 0 ((y,m+1)::rest)).map (1+·)=stops 0 ((y,m+1+1)::rest) := by
        simp only [stops,Nat.zero_add,List.map_cons]
        rw [show m+1+1=1+(m+1) by omega,stops_shift rest 1 (m+1)]
      have mapEnds : ((layerRunEnds xs).map (1+·)).map (·+1)=((layerRunEnds xs).map (·+1)).map (1+·) := by
        simp only [List.map_map,Function.comp_def,Nat.add_assoc]
      by_cases eq : x=y
      · subst y
        simp only [parseRuns,h,if_true,layerRunEnds,hd,mapEnds,ends,move,true_and]
        refine ⟨?_,?_⟩
        · rw [←de];simp [expand,List.replicate_succ]
        · intro row mem
          rcases List.mem_cons.mp mem with rfl|memb
          · omega
          · exact pos row (by simp [h,memb])
      · simp only [parseRuns,h,if_neg eq,layerRunEnds,hd,Option.some.injEq,Ne.symm eq,if_false,List.map_cons,Nat.zero_add,mapEnds,ends]
        refine ⟨?_,?_,?_⟩
        · rw [←de];simp [expand]
        · change 1::(stops 0 ((y,m+1)::rest)).map (1+·)=1::stops 1 ((y,m+1)::rest)
          exact congrArg (1::·) (by simpa using (stops_shift ((y,m+1)::rest) 1 0).symm)
        · intro row mem
          rcases List.mem_cons.mp mem with rfl|memb
          · exact Nat.zero_lt_succ 0
          · exact pos row (by simpa [h] using memb)

private theorem raw_center (s : W) (pre post : Rows) (x : ParseSymbol) (n j : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    endpoint s ((expand pre).length+j)=vol (expand pre)+(j+1)*x.spell.length := by
  have de := (table_rows s).1.symm
  rw [row] at de
  have eq : s=expand pre++(List.replicate n x++expand post) := by simpa [expand] using de
  rw [endpoint,eq,Nat.add_assoc,List.take_length_add_append,
      List.take_append_of_le_length (by simp;omega : j+1 ≤ (List.replicate n x).length)]
  simp [vol,fragmentSpelling,List.take_replicate,min_eq_left (show j+1 ≤ n by omega),List.flatMap_replicate,List.length_flatten]


private theorem weight_append (a b : List NumericRow) : weight (a++b)=weight a+weight b := by simp [weight]
private theorem weight_map (rows : Rows) : weight (rows.map packed)=vol (expand rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp [weight,vol,expand,fragmentSpelling,packed,List.flatMap_replicate,List.length_flatten] at ih ⊢
    omega

private theorem cached (t : RowTree) (h : ℕ) (g : Good operations h t) :
    t.measure=weight t.contents ∧ t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count := by
  have ⟨sm,hi,cn,low,_,_⟩ := (measured_sequence_splice NumericRow ℕ operations weight (fun x => by simp [weight,operations])
    weight_append).2 h t g
  exact ⟨sm,hi,cn,low⟩

private theorem take_shift (a b : List NumericRow) (n : ℕ) (lo : a.length ≤ n) :
    weight ((a++b).take n)=weight a+weight (b.take (n-a.length)) := by
  nth_rw 1 [←Nat.add_sub_of_le lo]
  rw [List.take_length_add_append,weight_append]

private theorem read_spec (t : RowTree) (h : ℕ) (g : Good operations h t) (off q : ℕ) (valid : q<t.count) :
    (lookup off q t).1=(off+weight (t.contents.take q),t.contents[q]'(by rw [←(cached t h g).2.2.1];exact valid)) ∧
      (lookup off q t).2=h+1 := by
  induction g generalizing off q with
  | leaf x =>
    have zero : q=0 := by change q<1 at valid;omega
    simp [zero,tip,Tree.contents,lookup,weight]
  | @two h a b ga gb ia ib =>
    change q<a.count+b.count at valid
    obtain ⟨ma,_,ca,_⟩ := cached a h ga
    obtain ⟨_,_,cb,_⟩ := cached b h gb
    simp only [pair,lookup,Tree.contents,operations]
    by_cases small : q<a.count
    · have qc : q<a.contents.length := by omega
      rw [if_pos small,List.take_append_of_le_length qc.le,List.getElem_append_left qc]
      obtain ⟨read,time⟩ := ia off q small
      simp [read,time]
    · have wide : a.contents.length ≤ q := by omega
      rw [if_neg small,take_shift _ _ _ wide,List.getElem_append_right wide]
      obtain ⟨read,time⟩ := ib (off+a.measure) (q-a.count) (by omega)
      rw [read,time]
      simp [ma,ca,Nat.add_assoc]
  | @three h a b c ga gb gc ia ib ic =>
    change q<a.count+b.count+c.count at valid
    obtain ⟨ma,_,ca,_⟩ := cached a h ga
    obtain ⟨mb,_,cb,_⟩ := cached b h gb
    obtain ⟨_,_,cc,_⟩ := cached c h gc
    simp only [triple,lookup,Tree.contents,operations,List.append_assoc]
    by_cases small : q<a.count
    · have qc : q<a.contents.length := by omega
      rw [if_pos small,List.take_append_of_le_length qc.le,List.getElem_append_left qc]
      obtain ⟨read,time⟩ := ia off q small
      simp [read,time]
    · have wide : a.contents.length ≤ q := by omega
      rw [if_neg small,take_shift _ _ _ wide,List.getElem_append_right wide]
      by_cases mid : q<a.count+b.count
      · have qb : q-a.contents.length<b.contents.length := by omega
        rw [if_pos mid,List.take_append_of_le_length qb.le,List.getElem_append_left qb]
        obtain ⟨read,time⟩ := ib (off+a.measure) (q-a.count) (by omega)
        rw [read,time]
        simp [ma,ca,Nat.add_assoc]
      · have qb : b.contents.length ≤ q-a.contents.length := by omega
        rw [if_neg mid,take_shift _ _ _ qb,List.getElem_append_right qb]
        obtain ⟨read,time⟩ := ic (off+a.measure+b.measure) (q-(a.count+b.count)) (by omega)
        rw [read,time]
        simp [ma,mb,ca,cb,Nat.add_assoc,Nat.sub_sub]

private theorem add_times (s : RowSeq) (r : ℕ) (ok : Sound operations s) :
    ((offsets (counted s) r).map (fun i => (read s i).2)).sum=
      (offsets (counted s) r).length*(height s+1) := by
  cases s with
  | none => simp [counted,height,offsets]
  | some t =>
    have gt := ok t rfl
    have readAt (q : ℕ) (member : q∈offsets (counted (some t)) r) : (read (some t) q).2=height (some t)+1 := by
      exact (read_spec t t.height gt 0 q ((offset_mem ..).mp member).1).2
    have identical := List.map_congr_left (g:=fun _ => height (some t)+1) readAt
    rw [identical]
    simp

private theorem selected (s : W) (tree : RowSeq) (depth a r : ℕ) (sound : Sound operations tree)
    (source : flatten tree=(parseRuns s).map packed) :
    (select tree depth a r).1=centers s depth a r ∧ counted tree=(parseRuns s).length := by
  cases tree with
  | none =>
    have no : parseRuns s=[] := by simpa [flatten] using source.symm
    simp [select,counted,centers,no,offsets]
  | some t =>
    have good := sound t rfl
    have sz := (cached t _ good).2.2.1
    have seq : t.contents=(parseRuns s).map packed := by simpa [flatten] using source
    have total : counted (some t)=(parseRuns s).length := by simpa [counted,seq] using sz
    refine ⟨?_,total⟩
    simp only [select,List.flatMap_map,total,centers]
    apply List.flatMap_congr
    intro q member
    have ok : q<(parseRuns s).length := ((offset_mem ..).mp member).1
    have qok : q<t.count := by change t.count=_ at total;omega
    let row:=(parseRuns s)[q]
    let pre:=(parseRuns s).take q
    let post:=(parseRuns s).drop (q+1)
    have cut : parseRuns s=pre++row::post := by
      have eq := List.take_append_drop q (parseRuns s)
      rw [List.drop_eq_getElem_cons ok] at eq
      exact eq.symm
    have sourceRow : (parseRuns s).getD q (ParseSymbol.letter 0,0)=row := by simp [row,List.getD_eq_getElem?_getD,ok]
    have readRow := (read_spec t t.height good 0 q qok).1
    have numRow : (read (some t) q).1=(vol (expand pre),packed row) := by
      change (lookup 0 q t).1=_
      rw [readRow]
      simp only [Nat.zero_add]
      simp [seq,pre,row,←List.map_take,weight_map]
    rw [numRow,sourceRow]
    apply List.map_congr_left
    intro d mem
    have bound : d<row.2 := ((offset_mem ..).mp mem).1
    exact (raw_center s pre post row.1 row.2 d cut bound).symm

theorem solution (s : List ParseSymbol) (tree : RowSeq) (depth alpha reach : ℕ)
    (sound : Sound operations tree) (source : flatten tree=(parseRuns s).map packed) :
    let data:=select tree depth alpha reach
    data.1=centers s depth alpha reach ∧
      data.2=(offsets (parseRuns s).length (depth+reach)).length*(height tree+1) ∧
      data.2 ≤ (2*(depth+reach+1))*(height tree+1) ∧
      height tree ≤ Nat.clog 2 ((parseRuns s).length+1) := by
  obtain ⟨ends,sz⟩ := selected s tree depth alpha reach sound source
  have work := add_times tree (depth+reach) sound
  have total : (select tree depth alpha reach).2=(offsets (parseRuns s).length (depth+reach)).length*(height tree+1) := by
    simpa only [select,List.map_map,Function.comp_def,sz] using work
  refine ⟨ends,total,total.le.trans (Nat.mul_le_mul_right _ (offset_length ..)),?_⟩
  cases tree with
  | none => simp [height]
  | some t =>
    have power := (cached t t.height (sound t rfl)).2.2.2
    change t.count=(parseRuns s).length at sz
    change t.height ≤ Nat.clog 2 ((parseRuns s).length+1)
    have greater := Nat.le_pow_clog (b:=2) (by decide) ((parseRuns s).length+1)
    apply Nat.le_of_lt (Nat.pow_lt_pow_iff_right (by decide : 1<2) |>.mp ?_)
    omega
