-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_substitution_terminal_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:24:47.484419+00:00
-- url     : https://prove2.me/submissions/1c0088e6-5ada-46a1-9013-5ff1b7bedc17

import Definitions.hex_4a.hex_60.Def_DynApproxIdx_Main_SubstitutionCoordinates
import Theorems.hex_b8.hex_d8.Thm_DynApproxIdx_Main_recursive_errata_substitution_queries
open DynApproxIdx.Main.SubstitutionErrata DynApproxIdx.Main.SubstitutionCoordinates HammingSumset729.Approximation
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.ErrataQueries DynApproxIdx.Main.StaticCatalogs
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting

private theorem self_handle (t : Tree) : Piece.sub t ∈ handles t := by cases t <;> simp [handles]

private theorem handle_ok (t : Tree) (d : ℕ) :
    (∀ p∈(route d t).lower, p∈handles t) ∧ (∀ p∈(route d t).upper, p∈handles t) ∧
    ∀ i∈(route d t).equal.toList, i∈contents t := by
  induction t with
  | empty => simp [route]
  | node a i b ha hb =>
    have sa := self_handle a
    have sb := self_handle b
    simp only [handles,contents,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_nil_iff,
      or_false] at ⊢
    by_cases h : d < i.1
    · simp only [route,if_pos h,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false]
      grind
    · by_cases j : i.1 < d
      · simp only [route,if_neg h,if_pos j,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false]
        grind
      · simp only [route,if_neg h,if_neg j,List.mem_cons,List.mem_nil_iff,or_false,Option.toList_some]
        grind

private theorem supported_payload (bs : List Bucket) (d : ℕ) :
    (∀ y∈payloads bs (splitAt bs d).lower, y∈groups bs) ∧
    (∀ y∈payloads bs (splitAt bs d).upper, y∈groups bs) ∧
    ∀ i∈(splitAt bs d).equal.toList, i∈contents (hierarchy bs) := by
  obtain ⟨l,u,e⟩ := handle_ok (hierarchy bs) d
  refine ⟨?_,?_,e⟩
  · intro y h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨p,l _ hp,rfl⟩
  · intro y h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨p,u _ hp,rfl⟩

private theorem pattern_length (r p : Word) (q : Word) (h : q∈corrected r p) :
    q.length ≤ p.length := by
  let d := lcp r p
  have full := List.take_append_drop d p
  have len := congrArg List.length full
  cases hR : r.drop d with
  | nil => simp [corrected,←show lcp r p=d by rfl,hR,d] at h
  | cons b rr =>
    cases hP : p.drop d with
    | nil => change q∈(match r.drop d,p.drop d with | b::_,a::ps => [p.take d++b::ps] | _,_ => []) at h
             simp [hR,hP] at h
    | cons a ps =>
      change q∈(match r.drop d,p.drop d with | b::_,a::ps => [p.take d++b::ps] | _,_ => []) at h
      rw [hR,hP] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rw [List.length_append,hP,List.length_cons] at len
      rcases h with rfl <;> simp only [List.length_append,List.length_cons] <;> omega

private theorem support_calls (r p : Word) (db : List Entry) (c : Call) (mem : c∈requests r p db) :
    Supports (familyH r db) c ∧
    (match c with | .all _ => True | .less q _ => q.length≤p.length | .same q _ => q.length < p.length) := by
  let bs := depthCatalogs r db
  let d := lcp r p
  let h := splitAt bs d
  have ⟨dl,du,de⟩ := supported_payload bs d
  rcases List.mem_append.mp mem with mem|mem
  · rcases List.mem_append.mp mem with mem|mem
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp mem
      refine ⟨?_,le_rfl⟩
      change transform (corrected r) ys ∈ _ ++ _ ++ _
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ys,dl ys hy,rfl⟩))
    · obtain ⟨ys,hy,m⟩ := List.mem_flatMap.mp mem
      have hy' := du ys hy
      unfold last at m
      split at m
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨List.mem_append_left _ hy',trivial⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
        exact ⟨List.mem_append_left _ (List.mem_append_right _ hy'),pattern_length r p q hq⟩
  · obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp mem
    let ys := suffixes i.1 (contentsOf bs i.1)
    have ysMem : ys∈depthSuffixes bs := List.mem_map.mpr ⟨i,de _ hi,rfl⟩
    change c∈equalDepth (p.drop d) ys at m
    cases ep : p.drop d with
    | nil =>
      rw [ep] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨List.mem_append_right _ ysMem,trivial⟩
    | cons x ps =>
      rw [ep] at m
      let sy := symbolBins ys
      have ⟨sl,su,se⟩ := supported_payload sy (x+1)
      have plen := congrArg List.length ep
      simp only [List.length_drop,List.length_cons] at plen
      rcases List.mem_append.mp m with mm|mm
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mm
        have zm : z ∈ (depthSuffixes bs).flatMap (fun x => groups (symbolBins x)) :=
          List.mem_flatMap.mpr ⟨ys,ysMem,(List.mem_append.mp hz).elim (sl z) (su z)⟩
        exact ⟨List.mem_append_right _ (List.mem_map_of_mem (f:=transform tails) zm),by omega⟩
      · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mm
        refine ⟨List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨ys,ysMem,List.mem_map.mpr ⟨a,se _ ma,rfl⟩⟩,rfl⟩,by omega⟩

private theorem layer_present (lower : Word → List Entry → List Slice)
    (keep : List Entry → List (List Entry)) (m f : ℕ) (p : Word) (db : List Entry)
    (bounds : p.length ≤ f ∧ f ≤ m)
    (small : ∀ q : Word, q.length ≤ m → ∀ xs, ∀ s∈lower q xs, s.catalog∈keep xs) :
    ∀ s∈layerH lower f p db, s.catalog ∈ prepareLayerH keep m db := by
  induction m generalizing f p db with
  | zero =>
    have ef : f=0 := by omega
    subst f
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact .head _
  | succ m ih =>
    cases f with
    | zero =>
      intro s hs
      obtain rfl := List.mem_singleton.mp hs
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      exact .head _
    | succ f =>
      intro s hs
      obtain ⟨c,hc,sl⟩ := List.mem_flatMap.mp hs
      have ⟨allowed,sz⟩ := support_calls _ _ _ _ hc
      cases c with
      | all ys =>
        obtain rfl := List.mem_singleton.mp sl
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ allowed))
      | less q ys =>
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨ys,allowed,small q (by omega) ys _ sl⟩))
      | same q ys =>
        have childProof := ih f q ys ⟨by omega,by omega⟩ (fun w h => small w (by omega)) s sl
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ys,allowed,childProof⟩)

private theorem catalogsH (k m : ℕ) (db : List Entry) :
    ∀ p : Word, p.length ≤ m → ∀ s∈locateH k p db, s.catalog ∈ prepareH k m db := by
  induction k generalizing m db with
  | zero =>
    intro p _ s h
    obtain rfl := List.mem_singleton.mp h
    exact .head _
  | succ k ih =>
    intro p h
    exact layer_present (locateH k) (prepareH k m) m p.length p db ⟨le_rfl,h⟩
      (fun q h xs => ih m xs q h)

open DynApproxIdx.Main DynApproxIdx.Main.IndexedErrata DynApproxIdx.Main.TerminalPairs
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataQueries
open DynApproxIdx.Main.StaticCatalogs PMEdits.Main

private theorem pool_split (db : List Entry) (pool : List (List Entry)) (h : db∈pool) :
    ∃ a b, pool.flatten=a++db++b ∧ offset db pool=a.length := by
  induction pool with
  | nil => simp at h
  | cons c cs ih =>
    by_cases q : db=c
    · subst c;exact ⟨[],cs.flatten,rfl,by simp [offset]⟩
    · obtain ⟨a,b,e,off⟩ := ih ((List.mem_cons.mp h).resolve_left q)
      exact ⟨c++a,b,by simp [e,List.append_assoc],by simp [offset,q,off]⟩

private theorem pos_cat (id off : ℕ) (as bs : List Entry) :
    positions id off (as++bs)=positions id off as ++ positions id (off+as.length) bs := by
  induction as generalizing off with
  | nil => simp [positions]
  | cons e es ih =>
    by_cases h : e.1=id <;> simp [positions,h,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem pos_bound (id off : ℕ) (es : List Entry) :
    ∀ x∈positions id off es, off < x ∧ x ≤ off+es.length := by
  induction es generalizing off with
  | nil => simp [positions]
  | cons e es ih =>
    intro x h
    by_cases yes : e.1=id
    · simp [positions,yes] at h
      rcases h with rfl|h
      · simp
      · have := ih (off+1) x h;simp;omega
    · simp [positions,yes] at h
      have := ih (off+1) x h;simp;omega

private theorem pos_len (id off : ℕ) (es : List Entry) :
    (positions id off es).length=(es.map Prod.fst).count id := by
  induction es generalizing off with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.1=id <;> simp [positions,h,ih,List.count_cons]

private theorem window_count (id : ℕ) (s : Slice) (pool : List (List Entry)) (h : s.catalog∈pool) :
    ((positions id 0 pool.flatten).filter (fun x => covers (window pool s) x)).length=(output s).count id := by
  obtain ⟨a,b,ep,off⟩ := pool_split s.catalog pool h
  let before := a ++ s.catalog.take s.lo
  let middle := (s.catalog.drop s.lo).take (s.hi-s.lo)
  let after := (s.catalog.drop s.lo).drop (s.hi-s.lo) ++ b
  have E : pool.flatten=before++middle++after := by
    let u := s.catalog.take s.lo
    let v := s.catalog.drop s.lo
    let z := v.drop (s.hi-s.lo)
    have uv : u++v=s.catalog := List.take_append_drop .. 
    have mz : middle++z=v := List.take_append_drop ..
    change pool.flatten=(a++u)++middle++(z++b)
    calc
      _ = a++s.catalog++b := ep
      _ = a++(u++(middle++z))++b := by rw [mz,uv]
      _ = _ := by simp only [List.append_assoc]
  have W : window pool s=(before.length+1,before.length+middle.length) := by
    simp [window,off,before,middle,List.length_take]
  rw [E,W,pos_cat,pos_cat,List.filter_append,List.filter_append]
  have bef : ((positions id 0 before).filter fun x => covers (before.length+1,before.length+middle.length) x)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx yes
    have := (pos_bound id 0 before x hx).2
    have low := (of_decide_eq_true yes).1
    omega
  have mid : ((positions id (0+before.length) middle).filter fun x => covers (before.length+1,before.length+middle.length) x)=positions id (0+before.length) middle := by
    apply List.filter_eq_self.mpr
    intro x hx
    have ⟨l,u⟩ := pos_bound _ _ _ _ hx
    apply decide_eq_true
    exact ⟨by omega,by omega⟩
  have aft : ((positions id (0+(before++middle).length) after).filter fun x => covers (before.length+1,before.length+middle.length) x)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx yes
    have := (pos_bound _ _ _ _ hx).1
    have high := (of_decide_eq_true yes).2
    simp only [List.length_append,Nat.zero_add] at this
    omega
  rw [bef,mid,aft,List.nil_append,List.append_nil,pos_len]
  rfl
private theorem sum_indices {α : Type} (f : α → ℕ) (xs : List α) :
    ∑ i : Fin xs.length, f xs[i] = (xs.map f).sum := by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_map])

private theorem filter_sum (xs : List ℕ) (w : Window) :
    (xs.map (fun x => if covers w x then 1 else 0)).sum =
      (xs.filter (fun x => covers w x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : covers w x <;> simp [h,ih,Nat.add_comm,List.filter_cons]

private theorem incidence (xs : List ℕ) (ws : List Window) :
    (axisHits xs ws).card=(ws.map fun w => (xs.filter (fun x => covers w x)).length).sum := by
  rw [axisHits,Finset.card_filter,Fintype.sum_prod_type_right]
  calc
    _ = ∑ j : Fin ws.length, (xs.filter (fun x => covers ws[j] x)).length := by
      apply Finset.sum_congr rfl
      intro j _
      exact (sum_indices (fun x => if covers ws[j] x then 1 else 0) xs).trans (filter_sum xs ws[j])
    _ = _ := sum_indices (fun w => (xs.filter (fun x => covers w x)).length) ws

theorem solution (k m : ℕ) (db : List Entry) (p : Word) (hp : p.length ≤ m) (id : ℕ) :
    let hits := axisHits (coordsH k m db id) (windowsH k m db p)
    (hits.Nonempty ↔ ∃ s, (id,s)∈db ∧ p.length ≤ s.length ∧ distance p (s.take p.length) ≤ k) ∧
    hits.card=((locateH k p db).flatMap output).count id ∧
    hits.card ≤ (db.map Prod.fst).count id := by
  let pool := prepareH k m db
  let slices := locateH k p db
  have card : (axisHits (coordsH k m db id) (windowsH k m db p)).card=(slices.flatMap output).count id := by
    rw [incidence,List.count_flatMap]
    apply congrArg List.sum
    change ((slices.map (window pool)).map _)=_
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    exact window_count id s pool (catalogsH k m db p hp s hs)
  obtain ⟨words,_,bound⟩ := recursive_errata_substitution_queries k p db id
  refine ⟨?_,card,card ▸ bound⟩
  rw [←Finset.card_pos,card,List.count_pos_iff]
  exact words
