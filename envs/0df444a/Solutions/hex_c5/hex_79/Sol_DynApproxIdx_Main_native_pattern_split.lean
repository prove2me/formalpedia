-- Prove2me | solution 1 for DynApproxIdx.Main.native_pattern_split
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:48:52.168645+00:00
-- url     : https://prove2.me/submissions/3c36f9f0-43f1-4e68-9ca2-dcc54a6c2824

import Definitions.hex_5c.hex_95.Def_DynApproxIdx_Main_PatternSplitNodes
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_monotone_fragment_levels
import Theorems.hex_b2.hex_78.Thm_DynApproxIdx_Main_balanced_native_trace
import Theorems.hex_8c.hex_25.Thm_DynApproxIdx_Main_balanced_native_execution
import Theorems.hex_ab.hex_95.Thm_DynApproxIdx_Main_common_maximal_edit_split

open DynApproxIdx.Main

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

private theorem tiling_hat (layer : ℕ → W) (out : W) (pieces : List FragmentPiece) (off : ℕ)
    (h : CoverLocated layer off pieces)
    (one : ∀ p∈pieces, ∀ atPos, PieceLocated layer atPos p →
      InCell out atPos (atPos+vol p.tokens)) :
    (fragmentHat out off (coverSpelling pieces).length).card ≤ pieces.length := by
  induction pieces generalizing off with
  | nil => simp [fragmentHat,coverSpelling]
  | cons p ps ih =>
    have self := one_hat (one p (by simp) _ h.1)
    have tail := ih (off+vol p.tokens) h.2 (fun z hz => one z (by simp [hz]))
    have cut := hat_concat out off (vol p.tokens) (coverSpelling ps).length
    change (fragmentHat out off ((fragmentSpelling p.tokens)++coverSpelling ps).length).card ≤ _
    rw [List.length_append]
    simp only [List.length_cons]
    exact cut.trans (by omega)


private theorem run_piece (layer : ℕ → W) (ops : List FragmentPass) (path : CompressionPath layer 0 ops)
    (j : ℕ) (loc : j ≤ ops.length) (p : FragmentPiece) (off : ℕ) (hp : PieceLocated layer off p)
    (low : p.level ≤ j) (big : 1 < p.arity → ops[p.level-0]?=some .runs) :
    InCell (runLevel (layer j)) off (off+vol p.tokens) := by
  by_cases eq : p.level=j
  · obtain ⟨pos,a,b,base,tag⟩ := hp
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have nt : p.tokens=List.replicate (n+1) p.symbol := by simp [FragmentPiece.tokens,en]
    rw [←eq,base,←tag,nt]
    exact run_cell a b p.symbol n
  · exact rising .runs (piece_moves layer 0 j ops path (by omega) p off hp (by omega) (by omega) big)

private theorem local_run_count (s a b : W) (ops : List FragmentPass) (layer : ℕ → W) (j : ℕ)
    (path : CompressionPath layer 0 ops) (base : layer 0=a++s++b)
    (inside : j ≤ ops.length) (top : fragmentLevel s ops ≤ j)
    (finished : (layer ops.length).length ≤ 1) :
    (fragmentHat (runLevel (layer j)) (vol a) (vol s)).card ≤ 2*ops.length+1 := by
  obtain ⟨text,proof⟩ := context_insensitive_fragment_cover 0 s ops
  obtain ⟨whereAt,lim⟩ := proof layer a b path base
  have height := ((monotone_fragment_levels s [] [] ops).2 0).1
  have one := tiling_hat layer (runLevel (layer j)) _ _ whereAt (fun p hp off loc => by
    have low := height p hp
    exact run_piece layer ops path j inside p off loc (by omega) (births 0 s ops p hp).2)
  rw [text] at one
  simp only [Nat.zero_add] at lim
  exact one.trans (lim.trans (by omega))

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

private theorem singleton_depth (x : ParseSymbol) (ops : List FragmentPass) : fragmentLevel [x] ops=0 := by
  cases ops with
  | nil => rfl
  | cons op ops =>
    have en : retainedFragment op [x]=[] := by
      cases op with
      | runs => rfl
      | half L =>
        by_cases hx : x∈L <;> simp [retainedFragment,fragmentCut,clipFragmentEnd,hx,FragmentPass.apply,halfLevel]
    exact if_pos en

private theorem oracle_input (P : List ℕ) (ops : List FragmentPass) (k : ℕ) (hk : 0 < k) (hm : k < P.length) :
    IsBMRDInput k P.length (max 1 ops.length) (patternLevelOracle P ops) := by
  refine ⟨hk,hm,by omega,?_,?_,?_⟩
  · intro l r s t sl lr rt _
    let w := P.map ParseSymbol.letter
    have e : layerSlice w s t=layerSlice w s l++layerSlice w l r++layerSlice w r t := by
      rw [slice_join w sl (by omega),slice_join w (by omega) rt]
    change fragmentLevel (layerSlice w l r) ops ≤ fragmentLevel (layerSlice w s t) ops
    rw [e]
    exact (monotone_fragment_levels _ _ _ _).1
  · intro l r _ _
    exact (depth_le _ _).trans (le_max_right _ _)
  · intro i hi
    let w := P.map ParseSymbol.letter
    have lt : i < w.length := by simpa [w] using hi
    change fragmentLevel ((w.drop i).take (i+1-i)) ops=0
    rw [List.drop_eq_getElem_cons lt,show i+1-i=1 by omega]
    exact singleton_depth _ _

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
        rcases hp with rfl | tailMem
        · simp
        · have e := ih (by simp [eq,tailMem])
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
    rw [vp]
    exact Nat.mul_pos e.1 (all _ e.2)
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
        rw [vpair]; omega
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

private theorem layer_props (P : List ℕ) (ops : List FragmentPass) (layer : ℕ → W)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (v : ℕ) (hv : v ≤ ops.length) : positive (layer v) ∧ vol (layer v)=P.length := by
  induction v with
  | zero =>
    rw [base]
    constructor
    · intro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.zero_lt_succ 0
    · induction P with
      | nil => rfl
      | cons x xs ih =>
        simp [vol,fragmentSpelling,List.flatMap_map,ParseSymbol.spell]
  | succ v ih =>
    have ir := ih (by omega)
    have e := path_at layer 0 ops path v ops[v] (List.getElem?_eq_getElem (by omega))
    simp only [Nat.zero_add] at e
    rw [e]
    exact ⟨keep_positive _ _ ir.1,(congrArg List.length (pass_spelling _ _)).trans ir.2⟩

private theorem whole_count (s : W) (good : positive s) :
    s.length ≤ (fragmentHat s 0 (vol s)).card := by
  have sub : Finset.range s.length ⊆ fragmentHat s 0 (vol s) := by
    intro i hi
    have lt := Finset.mem_range.mp hi
    let a := s.take i
    let b := s.drop (i+1)
    have raw : s=a++s[i]::b := by
      simpa only [a,b,List.drop_eq_getElem_cons lt] using (List.take_append_drop i s).symm
    have inc := good s[i] (List.getElem_mem _)
    have vs : vol s=vol a+s[i].spell.length+vol b := by
      simpa only [vc,va,Nat.add_assoc] using congrArg vol raw
    have atOff : fragmentOwner s (vol a)=i := by
      have index : a.length=i := by simp [a]; omega
      calc
        fragmentOwner s (vol a)=fragmentOwner (a++s[i]::b) (vol a) := congrArg (fun t => fragmentOwner t (vol a)) raw
        _ = a.length := owner_at _ _ _ _ le_rfl (by omega)
        _ = i := index
    exact Finset.mem_image.mpr ⟨vol a,Finset.mem_range.mpr (by omega),by simpa using atOff⟩
  simpa using Finset.card_le_card sub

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

private theorem splits_count (s : W) (radius : ℕ) :
    (patternSplitNodes s radius).card ≤ ((parseRuns s).length+1)*(2*radius+1) := by
  let ends := insert 0 (layerRunEnds s).toFinset
  let around (i : ℕ) := (Finset.Icc (i-radius) (i+radius)).filter (· < s.length)
  have size := Finset.card_biUnion_le_card_mul ends around (2*radius+1) (by
    intro i _
    have h := Finset.card_filter_le (s := Finset.Icc (i-radius) (i+radius)) (· < s.length)
    rw [Nat.card_Icc] at h
    exact h.trans (by omega))
  have count : ends.card ≤ (parseRuns s).length+1 := by
    have e := Finset.card_insert_le 0 (layerRunEnds s).toFinset
    have f := (layerRunEnds s).toFinset_card_le
    rw [ends_count] at f
    exact e.trans (by omega)
  exact size.trans (Nat.mul_le_mul_right _ count)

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

private theorem cut_hat_union (s : W) (m cap : ℕ) (I : List (ℕ × ℕ))
    (full : IsIntervalPartition m I)
    (sizes : ∀ J∈I, (fragmentHat s J.1 (J.2-J.1)).card ≤ cap) :
    (fragmentHat s 0 m).card ≤ I.length*cap := by
  let part (J : ℕ × ℕ) := fragmentHat s J.1 (J.2-J.1)
  have contained : fragmentHat s 0 m ⊆ I.toFinset.biUnion part := by
    intro z hz
    obtain ⟨t,tin,rfl⟩ := Finset.mem_image.mp hz
    have lt := Finset.mem_range.mp tin
    obtain ⟨J,src,covered⟩ := List.mem_flatMap.mp (full.2.mem_iff.mpr (List.mem_range.mpr lt))
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp covered
    refine Finset.mem_biUnion.mpr ⟨J,by simpa using src,?_⟩
    exact Finset.mem_image.mpr ⟨t-J.1,Finset.mem_range.mpr (by omega),congrArg (fragmentOwner s) (by omega)⟩
  have n := Finset.card_biUnion_le_card_mul I.toFinset part cap (fun j hj => sizes j (by simpa using hj))
  exact (Finset.card_le_card contained).trans (n.trans (Nat.mul_le_mul_right _ I.toFinset_card_le))

private theorem vletters (P : List ℕ) : vol (P.map ParseSymbol.letter)=P.length := by
  simp [vol,fragmentSpelling,List.flatMap_map,ParseSymbol.spell]

private theorem cell_partition (P : List ℕ) (ops : List FragmentPass) (layer : ℕ → W) (v k : ℕ)
    (I : List (ℕ × ℕ)) (ordered : IsBMRDOutput k P.length (patternLevelOracle P ops) I v)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (fin : (layer ops.length).length ≤ 1) :
    v ≤ ops.length ∧ (parseRuns (layer v)).length ≤ I.length*(2*ops.length+1) := by
  let val := patternLevelOracle P ops
  have allBelow : (∀ J∈I, val J.1 J.2 ≤ v) ∧ v ≤ ops.length := by
    obtain ⟨_,many,top,chain⟩ := ordered
    cases I with
    | nil => simp at many
    | cons hd tl =>
      have first : val hd.1 hd.2=v := by simpa [val] using top 0 (by omega)
      refine ⟨fun J mem => (list_highest val hd tl chain J mem).trans first.le,?_⟩
      rw [←first]
      exact depth_le _ _
  refine ⟨allBelow.2,?_⟩
  let w := P.map ParseSymbol.letter
  have blockHat (J : ℕ × ℕ) (mem : J∈I) :
      (fragmentHat (runLevel (layer v)) J.1 (J.2-J.1)).card ≤ 2*ops.length+1 := by
    have valid := ordered.1.1 J mem
    let l := J.1
    let r := J.2
    have a1 : l ≤ r := valid.1.le
    have b1 : r ≤ P.length := valid.2
    have split : layer 0=w.take l++layerSlice w l r++w.drop r := by
      have pieces := List.take_append_drop (r-l) (w.drop l)
      rw [List.drop_drop,show l+(r-l)=r by omega] at pieces
      rw [base,List.append_assoc,layerSlice,pieces,List.take_append_drop]
    have left : vol (w.take l)=l := by
      rw [show w.take l=(P.take l).map ParseSymbol.letter by simp [w],vletters,List.length_take]
      omega
    have len : vol (layerSlice w l r)=r-l := by
      rw [show layerSlice w l r=((P.drop l).take (r-l)).map ParseSymbol.letter by simp [w,layerSlice],
        vletters,List.length_take,List.length_drop]
      omega
    simpa only [left,len] using local_run_count (layerSlice w l r) (w.take l) (w.drop r) ops
      layer v path split allBelow.2 (allBelow.1 J mem) fin
  have hp := layer_props P ops layer path base v allBelow.2
  have all := whole_count (runLevel (layer v)) (keep_positive .runs _ hp.1)
  rw [vrun,hp.2] at all
  have tiles := cut_hat_union (runLevel (layer v)) P.length (2*ops.length+1) I ordered.1 blockHat
  simpa only [runLevel,List.length_map] using all.trans tiles


open PMEdits.Main

theorem solution (P : List ℕ) (k alpha : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0 < k) (hm : k < P.length)
    (path : CompressionPath layer 0 ops) (start : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) :
    let lam := max 1 ops.length
    let f := patternLevelOracle P ops
    ∃ (T : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      let out := oRun balancedOracleProgram ω k P.length lam f T
      Halted balancedOracleProgram out.1 ∧ out.2 ≤ T ∧
      T ≤ 30+(4*k+10)*(lam+1)*(120+12*Nat.clog 2 P.length)+10*(5*k*lam)+8*lam+12 ∧
      out.1.output=(qs.flatMap fun q => [1,q.1,q.2])++[0,I.length]++
        (I.flatMap fun q => [q.1,q.2])++[v] ∧
      IsBMRDOutput k P.length f I v ∧ I.length ≤ 5*k*lam ∧ v ≤ ops.length ∧
      (parseRuns (layer v)).length ≤ I.length*(2*ops.length+1) ∧
      (patternSplitNodes (layer v) alpha).card ≤ (5*k*lam*(2*ops.length+1)+1)*(2*alpha+1) ∧
      ∀ (X A B : List ℕ) (TL : ℕ → List ParseSymbol), ed P X ≤ k →
        CompressionPath TL 0 ops → TL 0=(A++X++B).map ParseSymbol.letter →
        ∃ (sym : ParseSymbol) (p q : ℕ), 0 < p ∧ p ≤ P.length ∧ 0 < q ∧ q ≤ X.length ∧
          LayerTokenEnd (layer v) sym p ∧ LayerTokenEnd (TL v) sym (A.length+q) ∧
          ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X := by
  let lam := max 1 ops.length
  let f := patternLevelOracle P ops
  have input : IsBMRDInput k P.length lam f := oracle_input P ops k hk hm
  obtain ⟨v,T,H,B,n,trace,good,ordered,small,work⟩ := balanced_native_trace input
  obtain ⟨clock,qs,steps,halt,output⟩ :=
    balanced_native_execution k P.length lam f input w width ω v T H B n trace good
  let I := H++T++descendingBuckets B v
  have runs := cell_partition P ops layer v k I ordered path start finished
  have ceiling : v ≤ lam := good.bound
  have calls (t : ℕ) : (oRun balancedOracleProgram ω k P.length lam f t).2 ≤ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [oRun, Function.iterate_succ_apply']
      change (oStep balancedOracleProgram ω P.length f (oRun balancedOracleProgram ω k P.length lam f t)).2 ≤ t+1
      unfold oStep
      split <;> dsimp only <;> omega
  change I.length ≤ 5*k*lam at small
  change clock ≤ 30+n*(120+12*Nat.clog 2 P.length)+(10*I.length+8*v+12) at steps
  have per := Nat.mul_le_mul_right (120+12*Nat.clog 2 P.length) work
  have bound : clock ≤ 30+(4*k+10)*(lam+1)*(120+12*Nat.clog 2 P.length)+10*(5*k*lam)+8*lam+12 := by omega
  refine ⟨clock,qs,I,v,halt,calls clock,bound,output,ordered,small,runs.1,runs.2,?_,?_⟩
  · exact (splits_count _ _).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (runs.2.trans (Nat.mul_le_mul_right _ small)) _))
  · intro X A B TL cost tp t0
    obtain ⟨sym,l,r,l',r',p,q,_,_,hp,pr,pe,hq,qr,qe,_,_,pk,tk,opt⟩ :=
      common_maximal_edit_split P X A B k v I ops layer TL ordered cost path tp start t0
    exact ⟨sym,p,q,by omega,pr.trans pe,by omega,qr.trans qe,pk,tk,opt⟩
