-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_named_fragment_lce
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:16:50.984258+00:00
-- url     : https://prove2.me/submissions/4a1fb175-923a-4dce-b3a6-e3b1e214816b

import Definitions.hex_13.hex_7f.Def_DynApproxIdx_Main_NamedFragmentLCE
import Theorems.hex_c0.hex_f4.Thm_DynApproxIdx_Main_indexed_canonical_fragment_keys
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
open DynApproxIdx.Main IndexedFragmentKeys NamedFragmentLCE TerminalPrefixSearch ErrataDivergence
private def named (names : List ParseSymbol) (p : FragmentPiece) : Piece := (p.level,names.idxOf p.symbol,p.arity)
private theorem clipped (names : List ParseSymbol) (n : ℕ) (r : Option FragmentRow) :
    clip n (r.map (tag names))=(trim n r).map (tag names) := by
  cases r with
  | none => rfl
  | some a => by_cases h : n=0 ∨ a.2=0 <;> simp [clip,trim,tag,h]
private theorem arm_eq (names : List ParseSymbol) (lv : ℕ) (r : Option FragmentRow) :
    arm lv (r.map (tag names))=(edgePiece lv r).map (named names) := by cases r <;> rfl
private theorem count_eq (names : List ParseSymbol) (r : Option FragmentRow) :
    ((r.map (tag names)).map Prod.snd).getD 0=arity r := by cases r <;> rfl
private theorem lookup (names : List ParseSymbol) (a : Array (Option FragmentRow)) (i : ℕ) :
    ((a.map (Option.map (tag names)))[i]?).join=(a[i]?.join).map (tag names) := by
  rw [Array.getElem?_map];cases a[i]? <;> rfl

private theorem named_key (names : List ParseSymbol) (top : Array ParseSymbol) (lv l r : ℕ) (rows : List Row) :
    keyAt (top.map names.idxOf) lv l r (rows.map (nameRow names)) =
      (keyFrom top lv l r rows).map (named names) := by
  induction rows generalizing lv l r with
  | nil => simp [keyAt,keyFrom,named,List.map_map,Function.comp_def,Array.toList_extract,List.map_drop,List.map_take]
  | cons row rows ih =>
    simp only [List.map_cons,keyAt,keyFrom,nameRow,lookup,clipped,arm_eq,count_eq,List.map_append]
    split <;> simp [ih]
private theorem arm_symbol {lv : ℕ} {a : Option FragmentRow} {length : ℕ} {p : FragmentPiece}
    (mem : p∈edgePiece lv (trim length a)) : ∃ t, a=some t ∧ p.symbol=t.1 := by
  cases a with
  | none => simp [trim,edgePiece] at mem
  | some v =>
    by_cases h : length=0 ∨ v.2=0
    · simp [trim,h,edgePiece] at mem
    · obtain rfl : p=(⟨lv,v.1,min length v.2⟩ : FragmentPiece) := by simpa [trim,h,edgePiece] using mem
      exact ⟨v,rfl,rfl⟩
private theorem source (top : Array ParseSymbol) (lv l r : ℕ) (rows : List Row) (p : FragmentPiece)
    (mem : p∈keyFrom top lv l r rows) : p.symbol∈symbols ⟨rows,top⟩ := by
  induction rows generalizing lv l r with
  | nil =>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    apply List.mem_append_left
    rw [Array.toList_extract] at hz
    exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
  | cons row rows ih =>
    change p.symbol∈top.toList++(rowSymbols row++rows.flatMap rowSymbols)
    have member (a : Array (Option FragmentRow)) (i : ℕ) (v : FragmentRow) (h : a[i]?.join=some v) :
        some v∈a.toList := by
      cases g : a[i]? with
      | none => simp [g] at h
      | some o =>
        have e : o=some v := by simpa [g] using h
        rw [←e];exact List.mem_of_getElem? (by simpa using g)
    have arm_mem (a : Array (Option FragmentRow)) (i n : ℕ)
        (accept : ∀ t∈a.toList,t∈row.left.toList++row.right.toList)
        (h : p∈edgePiece lv (trim n (a[i]?.join))) : p.symbol∈rowSymbols row := by
      obtain ⟨v,hv,eq⟩ := arm_symbol h
      exact List.mem_filterMap.mpr ⟨some v,accept _ (member a i v hv),by simp [eq]⟩
    rcases List.mem_append.mp mem with hm|hr
    · rcases List.mem_append.mp hm with hl|hm
      · exact List.mem_append_right _ (List.mem_append_left _ (arm_mem _ _ _ (fun t h => List.mem_append_left _ h) hl))
      · split at hm
        · rcases List.mem_append.mp (ih _ _ _ hm) with t|t
          · exact List.mem_append_left _ t
          · exact List.mem_append_right _ (List.mem_append_right _ t)
        · simp at hm
    · exact List.mem_append_right _ (List.mem_append_left _ (arm_mem _ _ _ (fun t h => List.mem_append_right _ h) hr))

private theorem inject_keys (names : List ParseSymbol) (a b : List FragmentPiece)
    (ha : ∀ p∈a,p.symbol∈names) (hb : ∀ p∈b,p.symbol∈names)
    (eq : a.map (named names)=b.map (named names)) : a=b := by
  induction a generalizing b with
  | nil => simpa using eq.symm
  | cons v vs ih =>
    cases b with
    | nil => simp at eq
    | cons t ts =>
      obtain ⟨h,tail⟩ := List.cons.inj eq
      have sym : v.symbol=t.symbol := by
        have index := congrArg (fun z : Piece => z.2.1) h
        change names.idxOf v.symbol=names.idxOf t.symbol at index
        have va := List.idxOf_lt_length_iff.mpr (ha v (by simp))
        have vb := List.idxOf_lt_length_iff.mpr (hb t (by simp))
        have ev := List.getElem_idxOf va
        have et := List.getElem_idxOf vb
        rw [←ev,←et];simp [index]
      have pr : v=t := by cases v;cases t;simp_all [named]
      rw [pr,ih ts (fun p hp => ha p (by simp [hp])) (fun p hp => hb p (by simp [hp])) tail]
private theorem seek_spec (fuel lo len target : ℕ) (probe : ℕ → Bool)
    (cap : len < 2^fuel) (low : lo ≤ target) (hi : target ≤ lo+len)
    (ordered : ∀ i, lo ≤ i → i<lo+len → (probe i = true ↔ target ≤ i)) :
    (seek fuel lo len probe).1=target ∧ (seek fuel lo len probe).2.length ≤ fuel ∧
      ∀ i : ℕ, i ∈ (seek fuel lo len probe).2 → lo ≤ i ∧ i < lo + len := by
  induction fuel generalizing lo len with
  | zero =>
    have : len=0 := by simpa using cap
    subst len
    simp [seek,show lo=target by omega]
  | succ f ih =>
    cases len with
    | zero => simp [seek,show lo=target by omega]
    | succ d =>
      let half := (d+1)/2
      let j := lo+half
      have l : lo≤j := by dsimp [j];omega
      have h : j<lo+(d+1) := by dsimp [j,half];omega
      have rest : j+1+(d-half) = lo+(d+1) := by dsimp [j,half];omega
      rw [pow_succ] at cap
      change ((if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).1 = target ∧
        (j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2).length ≤ f+1 ∧ _)
      by_cases b : probe j
      · have cond := (ordered j l h).mp b
        obtain ⟨eq,count,frame⟩ := ih lo half (by dsimp [half]; omega) low cond
          (fun i a b => ordered i a (by omega))
        refine ⟨by simpa [b] using eq,by simpa [b] using count,?_⟩
        intro i mem
        change i∈j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2 at mem
        simp only [b,ite_true,List.mem_cons] at mem
        rcases mem with rfl|m
        · exact ⟨l,h⟩
        · exact ⟨(frame _ m).1,((frame _ m).2).trans h⟩
      · have cond : ¬target≤j := fun e => b ((ordered j l h).mpr e)
        obtain ⟨eq,count,frame⟩ := ih (j+1) (d-half) (by dsimp [half];omega) (by omega) (by omega)
          (fun i a b => ordered i (by omega) (by omega))
        refine ⟨by simpa [b] using eq,by simpa [b] using count,?_⟩
        intro i mem
        change i∈j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2 at mem
        simp only [b,List.mem_cons] at mem
        rcases mem with rfl|m
        · exact ⟨l,h⟩
        · obtain ⟨a,b⟩ := frame _ m;omega


private theorem spelling (a : Word) : fragmentSpelling (a.map ParseSymbol.letter)=a := by
  induction a <;> simp_all [fragmentSpelling,ParseSymbol.spell]
private theorem sliced (a : Word) (l t : ℕ) :
    layerSlice (a.map ParseSymbol.letter) l (l+t) = ((a.drop l).take t).map ParseSymbol.letter := by
  simp [layerSlice,List.map_drop,List.map_take]

private theorem raw_eq (names : List ParseSymbol) (ops : List FragmentPass)
    (a b : Word) (l r t : ℕ) (al : l+t≤a.length) (br : r+t≤b.length)
    (allA : ∀ s∈symbols (build (a.map ParseSymbol.letter) ops), s∈names)
    (allB : ∀ s∈symbols (build (b.map ParseSymbol.letter) ops), s∈names) :
    readKey (encode names (build (a.map ParseSymbol.letter) ops)) l (l+t) =
      readKey (encode names (build (b.map ParseSymbol.letter) ops)) r (r+t) ↔
      (a.drop l).take t=(b.drop r).take t := by
  let ia := build (a.map ParseSymbol.letter) ops
  let ib := build (b.map ParseSymbol.letter) ops
  let ka := key ia l (l+t)
  let kb := key ib r (r+t)
  have ea : ka=fragmentCover 0 (((a.drop l).take t).map ParseSymbol.letter) ops :=
    ((indexed_canonical_fragment_keys _ ops).1 l (l+t) (by omega) (by simpa using al)).trans (by rw [sliced])
  have eb : kb=fragmentCover 0 (((b.drop r).take t).map ParseSymbol.letter) ops :=
    ((indexed_canonical_fragment_keys _ ops).1 r (r+t) (by omega) (by simpa using br)).trans (by rw [sliced])
  change keyAt _ _ _ _ _=keyAt _ _ _ _ _ ↔ _
  simp only [encode,named_key]
  change ka.map (named names)=kb.map (named names) ↔ _
  constructor
  · intro h
    have same := inject_keys names ka kb (fun x hx => allA x.symbol (source _ _ _ _ _ _ hx)) (fun x hx => allB x.symbol (source _ _ _ _ _ _ hx)) h
    rw [ea,eb] at same
    have eq := congrArg coverSpelling same
    rw [(context_insensitive_fragment_cover ..).1,(context_insensitive_fragment_cover ..).1,spelling,spelling] at eq
    exact eq
  · intro h;rw [ea,eb,h]

private theorem lcp_bound (a b : Word) : lcp a b ≤ min a.length b.length := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [lcp]
    | cons y b => by_cases h : x=y <;> simp [lcp,h] <;> have := ih b <;> omega
private theorem lcp_test (a b : Word) (n : ℕ) (ba : n≤a.length) (bb : n≤b.length) :
    a.take n=b.take n ↔ n≤lcp a b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    cases a with
    | nil => simp at ba
    | cons x a =>
      cases b with
      | nil => simp at bb
      | cons y b =>
        by_cases h : x=y
        · subst y;simp only [List.take_succ_cons,List.cons.injEq,true_and,lcp,ite_true]
          rw [ih a b (by simpa using ba) (by simpa using bb)];omega
        · simp [lcp,h]

theorem solution (ops : List FragmentPass) (a b : Word) (l r : ℕ)
    (al : l≤a.length) (br : r≤b.length) (names : List ParseSymbol)
    (coversA : ∀ s∈symbols (build (a.map ParseSymbol.letter) ops), s∈names)
    (coversB : ∀ s∈symbols (build (b.map ParseSymbol.letter) ops), s∈names) :
    let ia := build (a.map ParseSymbol.letter) ops
    let ib := build (b.map ParseSymbol.letter) ops
    let A := encode names ia
    let B := encode names ib
    let N := min (a.length-l) (b.length-r)
    let ans := search A B l r N
    ans.1=lcp (a.drop l) (b.drop r) ∧ ans.2.length ≤ Nat.clog 2 (N+1) ∧
    (∀ i∈ans.2, i<N ∧
      (readKey A l (l+i+1)).length ≤ 2*ops.length+(topLayer (a.map ParseSymbol.letter) ops).length ∧
      (readKey B r (r+i+1)).length ≤ 2*ops.length+(topLayer (b.map ParseSymbol.letter) ops).length) ∧
    (∀ t≤N, readKey A l (l+t)=readKey B r (r+t) ↔ (a.drop l).take t=(b.drop r).take t) := by
  intro ia ib A B N ans
  have cmp (t : ℕ) (ht : t≤N) : readKey A l (l+t)=readKey B r (r+t) ↔ (a.drop l).take t=(b.drop r).take t :=
    raw_eq names ops a b l r t (by dsimp [N] at ht;omega) (by dsimp [N] at ht;omega)
      coversA coversB
  let target := lcp (a.drop l) (b.drop r)
  have cap : target≤N := by simpa [target,N] using lcp_bound (a.drop l) (b.drop r)
  have monot (i : ℕ) (_lower : 0 ≤ i) (hi : i < 0 + N) : probe A B l r i=true ↔ target ≤ i := by
    have test := (cmp (i+1) (by omega)).trans (lcp_test _ _ _ (by simp;dsimp [N] at hi;omega) (by simp;dsimp [N] at hi;omega))
    simp only [probe,decide_eq_true_eq]
    change ¬readKey A l (l+(i+1))=readKey B r (r+(i+1)) ↔ target ≤ i
    rw [test];dsimp [target];omega
  have lengthCap : N < 2^(Nat.clog 2 (N+1)) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
  have ⟨eq,len,mem⟩ := seek_spec _ 0 N target (probe A B l r) lengthCap (by omega) (by omega) monot
  refine ⟨eq,len,?_,cmp⟩
  intro i hi
  have keylen (w : Word) (u v : ℕ) :
      (readKey (encode names (build (w.map ParseSymbol.letter) ops)) u v).length≤2*ops.length+(topLayer (w.map ParseSymbol.letter) ops).length := by
    simp only [readKey,encode,named_key,List.length_map]
    exact (indexed_canonical_fragment_keys _ ops).2.1 u v
  exact ⟨by have := (mem i hi).2;omega,keylen ..,keylen ..⟩
