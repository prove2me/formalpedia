-- Prove2me | solution 1 for DynApproxIdx.Main.bounded_anchor_catalog_update
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:25:19.447024+00:00
-- url     : https://prove2.me/submissions/c61b3f39-802f-4e15-8183-bb06b23a1248

import Definitions.hex_6d.hex_6d.Def_DynApproxIdx_Main_LocalAnchorCatalog
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main DynApproxIdx.Main.AnchorCatalog PMEdits.Main
private abbrev W := List ParseSymbol
private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

private theorem leading (x : ParseSymbol) (s : W) :
    ∃ n rest, x::s=List.replicate (n+1) x ++ rest ∧ ∀ y∈rest.head?,y≠x := by
  induction s with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons y ys ih =>
    by_cases h : y=x
    · subst y
      obtain ⟨n,t,eq,edge⟩ := ih
      exact ⟨n+1,t,by rw [List.replicate_succ (n := n+1),List.cons_append,←eq],edge⟩
    · exact ⟨0,y::ys,rfl,by simpa using h⟩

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

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private theorem run_subadd (p s : W) : (runLevel (p++s)).length ≤ (runLevel p).length+(runLevel s).length := by
  simp only [runLevel,List.length_map]
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.singleton_append,rows_length]
      split <;> simp [parseRuns]
    | cons y ys =>
      rw [List.cons_append,rows_length,rows_length x (y::ys)]
      change _ + (if (y::(ys++s)).head?=some x then 0 else 1) ≤ _
      simp only [List.head?_cons]
      by_cases h : some y = some x <;> simp [h] at * <;> omega

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

private theorem run_hold_left (p : W) :
    ∃ p0 hold, p=p0++hold ∧ (runLevel hold).length ≤ 1 ∧ ∀ mid, boundary (· ≠ ·) p0 (hold++mid) := by
  cases eq : p.reverse with
  | nil =>
    have hp : p=[] := by simpa using congrArg List.reverse eq
    exact ⟨[],[],hp,by simp [runLevel,parseRuns],by simp [boundary]⟩
  | cons x xs =>
    obtain ⟨n,rest,first,marks⟩ := leading x xs
    have split : p=rest.reverse++List.replicate (n+1) x := by
      simpa using congrArg List.reverse (eq.trans first)
    refine ⟨rest.reverse,List.replicate (n+1) x,split,by simp [runLevel,rep_rows],?_⟩
    intro mid y hy z hz
    have hxz : x=z := by simpa [List.replicate_succ] using hz
    have hrest : y∈rest.head? := by simpa using hy
    exact hxz ▸ marks y hrest

private theorem run_hold_right (s : W) :
    ∃ hold s0, s=hold++s0 ∧ (runLevel hold).length ≤ 1 ∧ ∀ mid, boundary (· ≠ ·) (mid++hold) s0 := by
  cases s with
  | nil => exact ⟨[],[],rfl,by simp [runLevel,parseRuns],by simp [boundary]⟩
  | cons x xs =>
    obtain ⟨n,rest,first,marks⟩ := leading x xs
    refine ⟨List.replicate (n+1) x,rest,first,by simp [runLevel,rep_rows],?_⟩
    intro mid y hy z hz
    have hxy : x=y := by simpa [List.getLast?_append,List.getLast?_replicate] using hy
    exact hxy ▸ (marks z hz).symm

/-- Pull all complete context runs out in both directions. The withheld prefix and
suffix may each be extremely long, but each contributes at most one run token. -/
private theorem run_context (p s : W) :
    ∃ pre post, ∀ mid : W, ∃ d : W, runLevel (p++mid++s)=pre++d++post ∧ d.length ≤ mid.length+2 := by
  obtain ⟨p0,hp,peq,pl,lp⟩ := run_hold_left p
  obtain ⟨hs,s0,seq,sl,rs⟩ := run_hold_right s
  refine ⟨runLevel p0,runLevel s0,?_⟩
  intro m
  refine ⟨runLevel ((hp++m)++hs),?_,?_⟩
  · rw [peq,seq]
    have left := stable_run p0 (hp++m++hs++s0) (by simpa [List.append_assoc] using lp (m++hs++s0))
    have right := stable_run ((hp++m)++hs) s0 (rs (hp++m))
    simpa [List.append_assoc] using left.trans (by rw [right,List.append_assoc])
  · have a := run_subadd (hp++m) hs
    have b := run_subadd hp m
    have c := run_len m
    omega

private def halfSafe (left : Finset ParseSymbol) (x y : ParseSymbol) : Prop :=
  ¬ (x∈left ∧ y∉left)

private theorem stable_half (L : Finset ParseSymbol) (a b : W)
    (h : boundary (halfSafe L) a b) :
    halfLevel L (a++b) = halfLevel L a ++ halfLevel L b := by
  induction a using halfLevel.induct L with
  | case1 => simp [halfLevel]
  | case2 x =>
    cases b with
    | nil => simp [halfLevel]
    | cons y ys =>
      have miss := h x (by simp) y (by simp)
      change ¬ (x ∈ L ∧ y ∉ L) at miss
      change halfLevel L (x::y::ys) = x::halfLevel L (y::ys)
      rw [halfLevel,if_neg miss]
  | case3 x y xs hit ih =>
    have rr := ih (shortened (shortened h))
    rw [List.cons_append,List.cons_append,halfLevel,if_pos hit]
    conv_rhs => rw [halfLevel,if_pos hit,List.cons_append]
    rw [rr]
  | case4 x y xs miss ih =>
    have rr := ih (shortened h)
    rw [List.cons_append,List.cons_append,halfLevel,if_neg miss]
    conv_rhs => rw [halfLevel,if_neg miss,List.cons_append]
    rw [←List.cons_append,rr]

private theorem half_len (L : Finset ParseSymbol) (s : W) :
    (halfLevel L s).length ≤ s.length := by
  induction s using halfLevel.induct L with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y xs hit ih =>
    rw [halfLevel,if_pos hit]
    simp only [List.length_cons]
    omega
  | case4 x y xs miss ih =>
    rw [halfLevel,if_neg miss]
    simp only [List.length_cons] at *
    omega

private theorem half_hold_left (L : Finset ParseSymbol) (p : W) :
    ∃ p0 hold, p=p0++hold ∧ hold.length ≤ 1 ∧ ∀ mid, boundary (halfSafe L) p0 (hold++mid) := by
  cases eq : p.reverse with
  | nil =>
    have hp : p=[] := by simpa using congrArg List.reverse eq
    exact ⟨[],[],hp,by simp,by simp [boundary]⟩
  | cons x xs =>
    have split : p=xs.reverse++[x] := by simpa using congrArg List.reverse eq
    by_cases hx : x∈L
    · refine ⟨xs.reverse,[x],split,by simp,?_⟩
      intro mid y _ z hz pair
      have ex : x=z := by simpa using hz
      exact pair.2 (ex ▸ hx)
    · refine ⟨p,[],by simp,by simp,?_⟩
      intro mid y hy z _ pair
      have ex : x=y := by simpa [split,List.getLast?_append] using hy
      exact hx (ex.symm ▸ pair.1)

private theorem half_hold_right (L : Finset ParseSymbol) (s : W) :
    ∃ hold s0, s=hold++s0 ∧ hold.length ≤ 1 ∧ ∀ mid, boundary (halfSafe L) (mid++hold) s0 := by
  cases s with
  | nil => exact ⟨[],[],rfl,by simp,by simp [boundary]⟩
  | cons x xs =>
    by_cases hx : x∈L
    · refine ⟨[],x::xs,rfl,by simp,?_⟩
      intro mid y _ z hz pair
      have ex : x=z := by simpa using hz
      exact pair.2 (ex ▸ hx)
    · refine ⟨[x],xs,rfl,by simp,?_⟩
      intro mid y hy z _ pair
      have ex : x=y := by simpa [List.getLast?_append] using hy
      exact hx (ex.symm ▸ pair.1)

private theorem half_context (L : Finset ParseSymbol) (p s : W) :
    ∃ pre post, ∀ mid : W, ∃ d : W,
      halfLevel L (p++mid++s)=pre++d++post ∧ d.length ≤ mid.length+2 := by
  obtain ⟨p0,hp,peq,pl,lp⟩ := half_hold_left L p
  obtain ⟨hs,s0,seq,sl,rs⟩ := half_hold_right L s
  refine ⟨halfLevel L p0,halfLevel L s0,?_⟩
  intro m
  refine ⟨halfLevel L ((hp++m)++hs),?_,?_⟩
  · rw [peq,seq]
    have left := stable_half L p0 (hp++m++hs++s0) (by simpa [List.append_assoc] using lp (m++hs++s0))
    have right := stable_half L ((hp++m)++hs) s0 (rs (hp++m))
    simpa [List.append_assoc] using left.trans (by rw [right,List.append_assoc])
  · have a := half_len L ((hp++m)++hs)
    simp only [List.length_append] at a
    omega

private theorem rows_gap (p s : W) :
    ∃ (before after : Rows), ∀ mid : W, ∃ d : Rows,
      parseRuns (p++mid++s)=before++d++after ∧ d.length ≤ mid.length+2 := by
  obtain ⟨p0,hp,peq,pl,lp⟩ := run_hold_left p
  obtain ⟨hs,s0,seq,sl,rs⟩ := run_hold_right s
  refine ⟨parseRuns p0,parseRuns s0,?_⟩
  intro m
  refine ⟨parseRuns ((hp++m)++hs),?_,?_⟩
  · rw [peq,seq]
    have left := stable_rows p0 (hp++m++hs++s0) (by simpa [List.append_assoc] using lp (m++hs++s0))
    have right := stable_rows ((hp++m)++hs) s0 (rs (hp++m))
    simpa [List.append_assoc] using left.trans (by rw [right,List.append_assoc])
  · have a := run_subadd (hp++m) hs
    have b := run_subadd hp m
    have c := run_len m
    have eq : (parseRuns ((hp++m)++hs)).length=(runLevel ((hp++m)++hs)).length := by simp [runLevel]
    rw [eq]
    omega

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

private theorem chunk_limit (a r : ℕ) (p l s : Rows) : (chunk a r p l s).length ≤ l.length*(2*(a+1)) := by
  induction l generalizing p with
  | nil => simp [chunk]
  | cons x xs ih =>
    rw [chunk,List.length_append]
    have part : (rowEntries a r p x (xs++s)).length≤2*(a+1) := by simpa [rowEntries] using offset_length x.2 a
    have rest := ih (p++[x])
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega

private theorem chunk_append (a r : ℕ) (p u v f : Rows) :
    chunk a r p (u++v) f=chunk a r p u (v++f)++chunk a r (p++u) v f := by
  induction u generalizing p with
  | nil => simp [chunk]
  | cons x xs ih => simp [chunk,ih,List.append_assoc]

private theorem common_right (a r : ℕ) (p first kept old new : Rows) (bound : r≤kept.length) :
    chunk a r p first (kept++old)=chunk a r p first (kept++new) := by
  induction first generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [chunk,chunk,ih (p++[x])]
    congr 1
    unfold rowEntries
    rw [←List.append_assoc xs kept old,←List.append_assoc xs kept new,
      List.take_append_of_le_length (by simp;omega : r≤(xs++kept).length),
      List.take_append_of_le_length (by simp;omega : r≤(xs++kept).length)]

private theorem common_left (a r : ℕ) (old new kept l f : Rows) (bound : r≤kept.length) :
    chunk a r (old++kept) l f=chunk a r (new++kept) l f := by
  induction l generalizing kept with
  | nil => rfl
  | cons x xs ih =>
    rw [chunk,chunk,List.append_assoc old kept [x],List.append_assoc new kept [x],ih (kept++[x]) (by simp;omega)]
    congr 1
    unfold rowEntries takeLast
    rw [List.reverse_append,List.reverse_append,
      List.take_append_of_le_length (by simpa using bound : r≤kept.reverse.length),
      List.take_append_of_le_length (by simpa using bound : r≤kept.reverse.length)]

private theorem affected (a r : ℕ) (p u v s : Rows) :
    ∃ commonP old new commonS : List Entry,
      chunk a r [] (p++u++s) []=commonP++old++commonS ∧
      chunk a r [] (p++v++s) []=commonP++new++commonS ∧
      old.length≤(u.length+2*r)*(2*(a+1)) ∧ new.length≤(v.length+2*r)*(2*(a+1)) := by
  let L:=p.take (p.length-r)
  let lp:=p.drop (p.length-r)
  let rs:=s.take r
  let R:=s.drop r
  have pe : p=L++lp := (List.take_append_drop ..).symm
  have se : s=rs++R := (List.take_append_drop ..).symm
  let head (w : Rows) := chunk a r [] L (lp++w++rs++R)
  let middle (w : Rows) := chunk a r L (lp++w++rs) R
  let tail (w : Rows) := chunk a r (L++lp++w++rs) R []
  have decomp (w : Rows) : chunk a r [] (p++w++s) []=head w++middle w++tail w := by
    conv_lhs => rw [pe,se,show L++lp++w++(rs++R)=L++(lp++w++rs)++R by simp [List.append_assoc]]
    rw [chunk_append a r [] (L++(lp++w++rs)) R [],chunk_append a r [] L (lp++w++rs) (R++[])]
    simp [head,middle,tail,List.append_assoc]
  have pre : head u=head v := by
    by_cases cap : r≤p.length
    · have h : r≤lp.length := by simp [lp];omega
      simpa only [head,List.append_assoc] using common_right a r [] L lp (u++(rs++R)) (v++(rs++R)) h
    · have z : L=[] := by simp [L,show p.length-r=0 by omega]
      simp [head,z,chunk]
  have post : tail u=tail v := by
    by_cases cap : r ≤ s.length
    · have h : r≤rs.length := by simp [rs,cap]
      exact common_left a r (L++lp++u) (L++lp++v) rs R [] h
    · have z : R=[] := List.drop_of_length_le (by omega)
      simp [tail,z,chunk]
  have budget (w : Rows) : (middle w).length≤(w.length+2*r)*(2*(a+1)) := by
    have l : lp.length ≤ r := by simp [lp];omega
    have q : rs.length ≤ r := by simp [rs]
    refine (chunk_limit a r L _ R).trans (Nat.mul_le_mul_right _ ?_)
    simp only [List.length_append];omega
  exact ⟨head u,middle u,middle v,tail u,decomp u,by rw [pre,post];exact decomp v,budget u,budget v⟩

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
private theorem rank_split (s : W) (i j : ℕ) (le : i ≤ j) :
    tokenRunRank s j=tokenRunRank s i+(tokenRunChanges s i j).card := by
  have join : tokenRunChanges s 0 j=tokenRunChanges s 0 i ∪ tokenRunChanges s i j := by
    ext x
    by_cases edge : x∈(layerRunEnds s).toFinset <;> simp only [tokenRunChanges,Finset.mem_inter,Finset.mem_union,Finset.mem_Ico,edge,Nat.zero_le,true_and,false_and,or_self]; omega
  have disj : Disjoint (tokenRunChanges s 0 i) (tokenRunChanges s i j) := by
    apply Finset.disjoint_left.mpr
    intro x h g
    simp only [tokenRunChanges,Finset.mem_inter,Finset.mem_Ico] at h g;omega
  rw [tokenRunRank,join,Finset.card_union_of_disjoint disj];rfl
private theorem rank_mono (s : W) {i j : ℕ} (le : i ≤ j) : tokenRunRank s i ≤ tokenRunRank s j := by
  rw [rank_split s i j le];omega
private theorem rank_real {s : W} {i : ℕ} (real : i<s.length) : tokenRunRank s i < tokenRunRank s s.length := by
  let last:=s.length-1
  have endok : last<s.length := by dsimp [last];omega
  have edge : last∈layerRunEnds s := (ends_spec _ _).mpr ⟨endok,by rw [List.getElem?_eq_getElem endok,List.getElem?_eq_none_iff.mpr (by dsimp [last];omega)];simp⟩
  have mem : last∈tokenRunChanges s i s.length := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr edge,Finset.mem_Ico.mpr ⟨by dsimp [last];omega,endok⟩⟩
  have h := Finset.card_pos.mpr ⟨last,mem⟩
  rw [rank_split s i _ real.le];omega
private theorem begin_limit (s : W) (r : ℕ) : tokenRunBegin s r ≤ s.length :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
private theorem before {s : W} {i : ℕ} (h : i<s.length) (r : ℕ) :
    i<tokenRunBegin s r ↔ tokenRunRank s i<r := by
  let U:=(Finset.range s.length).filter (fun j => tokenRunRank s j<r)
  change i<U.card ↔ _
  constructor
  · intro l
    by_contra miss
    have sub : U ⊆ Finset.range i := by
      intro j jm
      obtain ⟨_,jr⟩ := Finset.mem_filter.mp jm
      apply Finset.mem_range.mpr
      by_contra no
      have m := rank_mono s (show i≤j by omega)
      omega
    have card := Finset.card_le_card sub
    rw [Finset.card_range] at card;omega
  · intro low
    have sub : Finset.range (i+1) ⊆ U := by
      intro j jm
      have le : j ≤ i := by have a:=Finset.mem_range.mp jm;omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(rank_mono s le).trans_lt low⟩
    have card := Finset.card_le_card sub
    rwa [Finset.card_range] at card
private theorem limit_total (s : W) (r : ℕ) :
    tokenRunBegin s (min (tokenRunRank s s.length) r)=tokenRunBegin s r := by
  unfold tokenRunBegin
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  constructor
  · tauto
  · rintro ⟨hi,lt⟩;exact ⟨hi,rank_real hi,lt⟩
private theorem limits (s : W) (i radius : ℕ) (valid : i<s.length) :
    localRunLeft s i radius=tokenRunBegin s (tokenRunRank s i-radius) ∧
    localRunRight s i radius+1=tokenRunBegin s (min (tokenRunRank s s.length) (tokenRunRank s i+radius+1)) := by
  let q:=tokenRunBegin s (tokenRunRank s i-radius)
  let m:=tokenRunBegin s (tokenRunRank s i+radius+1)
  have qi : q ≤ i := by
    by_contra! h
    have low := (before valid _).mp h
    omega
  have qb : tokenRunRank s i-radius ≤ tokenRunRank s q := by
    by_contra! h
    have impossible := (before (s:=s) (i:=q) (by omega) _).mpr h
    change q<q at impossible
    omega
  have qcap : (tokenRunChanges s q i).card ≤ radius := by have gap := rank_split s q i qi;omega
  let L:=(Finset.Icc 0 i).filter (fun j => (tokenRunChanges s j i).card ≤ radius)
  have qin : q∈L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,qi⟩,qcap⟩
  let lo:=localRunLeft s i radius
  have chosenL : lo∈L := Finset.min'_mem L ⟨_,qin⟩
  have left : lo ≤ q := Finset.min'_le L _ qin
  obtain ⟨loRange,loCap⟩ := Finset.mem_filter.mp chosenL
  have loi := (Finset.mem_Icc.mp loRange).2
  have leftEq : lo=q := by
    by_contra h
    have low := (before (s:=s) (i:=lo) (by omega) (tokenRunRank s i-radius)).mp (by change lo<q;omega)
    have gap := rank_split s lo i loi
    omega
  have im : i < m := (before valid _).mpr (by omega)
  have mlast : m ≤ s.length := begin_limit _ _
  have low : tokenRunRank s (m-1)<tokenRunRank s i+radius+1 := (before (s:=s) (i:=m-1) (by omega) _).mp (by change m-1 < m;omega)
  have lastcap : (tokenRunChanges s i (m-1)).card ≤ radius := by have gap:=rank_split s i (m-1) (by omega);omega
  let U:=(Finset.Icc i (max i (s.length-1))).filter (fun j => (tokenRunChanges s i j).card ≤ radius)
  have rin : m-1∈U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,lastcap⟩
  let hi:=localRunRight s i radius
  have high : m-1 ≤ hi := Finset.le_max' U _ rin
  have chosenR : hi∈U := Finset.max'_mem U ⟨_,rin⟩
  obtain ⟨hiRange,hiCap⟩ := Finset.mem_filter.mp chosenR
  obtain ⟨ihi,edge⟩ := Finset.mem_Icc.mp hiRange
  have fit : hi<s.length := by omega
  have gap := rank_split s i hi ihi
  have cap : hi < m := (before fit _).mpr (by omega)
  exact ⟨leftEq,by rw [limit_total];change hi+1=m;omega⟩
private theorem sorted_ends (s : W) : (layerRunEnds s).Pairwise (· < ·) := by
  induction s with
  | nil => simp [layerRunEnds]
  | cons x xs ih =>
    have inc : ((layerRunEnds xs).map (1+·)).Pairwise (· < ·) := by
      simpa only [List.pairwise_map,Nat.add_lt_add_iff_left] using ih
    rw [layerRunEnds]
    split
    · exact inc
    · apply List.pairwise_cons.mpr
      refine ⟨?_,inc⟩
      intro i im
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
      omega

private theorem all_ends (s : W) : tokenRunRank s s.length=(layerRunEnds s).length := by
  have sub : (layerRunEnds s).toFinset ⊆ Finset.Ico 0 s.length := by
    intro i hit
    exact Finset.mem_Ico.mpr ⟨by omega,((ends_spec _ _).mp (List.mem_toFinset.mp hit)).1⟩
  have no : (layerRunEnds s).Nodup := (sorted_ends s).imp (fun h => Nat.ne_of_lt h)
  simp only [tokenRunRank,tokenRunChanges,Finset.inter_eq_left.mpr sub,List.toFinset_card_of_nodup no]

private theorem at_end (s : W) (j : ℕ) (valid : j<(layerRunEnds s).length) :
    tokenRunBegin s (j+1)=(layerRunEnds s)[j]+1 := by
  let L:=layerRunEnds s
  let e:=L[j]
  have sorted := List.pairwise_iff_getElem.mp (sorted_ends s)
  have no : L.Nodup := (sorted_ends s).imp (fun h => Nat.ne_of_lt h)
  have eq : L.toFinset ∩ Finset.Ico 0 (e+1)=(L.take (j+1)).toFinset := by
    ext z
    constructor
    · intro old
      obtain ⟨zm,zh⟩ := Finset.mem_inter.mp old
      have hi := (Finset.mem_Ico.mp zh).2
      obtain ⟨i,iv,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp zm)
      have inJ : i ≤ j := by
        by_contra h
        have rev := sorted j i valid iv (by omega)
        change e < L[i] at rev
        omega
      have inside : i<(L.take (j+1)).length := by simp;omega
      exact List.mem_toFinset.mpr (by simpa only [List.getElem_take] using List.getElem_mem (l:=L.take (j+1)) inside)
    · intro item
      obtain ⟨i,iv,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp item)
      have il : i<L.length := by simpa only [List.length_take] using (show i<L.length from by simp at iv;omega)
      have ij : i ≤ j := by simp at iv;omega
      have zval : L[i]=z := by simpa only [List.getElem_take] using eq
      refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (zval ▸ List.getElem_mem il),Finset.mem_Ico.mpr ⟨by omega,?_⟩⟩
      rcases ij.eq_or_lt with rfl|lt
      · change z<L[i]+1;omega
      · have less := sorted i j il valid lt
        change L[i]<e at less
        omega
  have rankE : tokenRunRank s (e+1)=j+1 := by
    change (L.toFinset ∩ Finset.Ico 0 (e+1)).card=_
    rw [eq,List.toFinset_card_of_nodup no.take,List.length_take]
    exact Nat.min_eq_left (show j+1 ≤ L.length from valid)
  have live : e<s.length := ((ends_spec _ _).mp (List.getElem_mem valid)).1
  have result : (Finset.range s.length).filter (fun i => tokenRunRank s i<j+1)=Finset.range (e+1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨_,ri⟩
      by_contra h
      have m := rank_mono s (show e+1 ≤ i by omega)
      omega
    · intro ie
      have h : e∈tokenRunChanges s i (e+1) := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem valid),Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
      have diff := Finset.card_pos.mpr ⟨_,h⟩
      have gap := rank_split s i (e+1) ie.le
      exact ⟨by omega,by omega⟩
  rw [tokenRunBegin,result,Finset.card_range]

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

private theorem stops_len (l : Rows) (o : ℕ) : (stops o l).length=l.length := by
  induction l generalizing o with
  | nil => rfl
  | cons x xs ih => simp [stops,ih]

private theorem total_rows (s : W) : tokenRunRank s s.length=(parseRuns s).length := by
  have eq := congrArg List.length (table_rows s).2.1
  simpa only [all_ends,List.length_map,stops_len] using eq

private theorem get_stop (l : Rows) (o j : ℕ) (h : j<l.length) :
    (stops o l)[j]'(by simpa [stops_len] using h)=o+(expand (l.take (j+1))).length := by
  induction l generalizing o j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => simp [stops,expand]
    | succ j =>
      have valid : j<xs.length := by simpa using h
      simpa only [stops,List.getElem_cons_succ,List.take_succ_cons,expand,List.flatMap_cons,
        List.length_append,List.length_replicate,Nat.add_assoc] using ih (o+x.2) j valid

private theorem begins (s : W) (r : ℕ) : tokenRunBegin s r=(expand ((parseRuns s).take r)).length := by
  cases r with
  | zero => simp [tokenRunBegin,expand]
  | succ j =>
    by_cases h : j<(parseRuns s).length
    · have h' : j<(layerRunEnds s).length := by simpa [←all_ends,total_rows] using h
      have eq := congrArg (fun (l : List ℕ) => l[j]?) (table_rows s).2.1
      rw [List.getElem?_map,List.getElem?_eq_getElem h',List.getElem?_eq_getElem (by rw [stops_len];exact h),get_stop _ _ _ h,Nat.zero_add] at eq
      rw [at_end s j h'];exact Option.some.inj eq
    · have bound : (parseRuns s).length≤j+1 := by omega
      rw [List.take_of_length_le bound,(table_rows s).1]
      apply le_antisymm (begin_limit ..)
      have eq : (Finset.range s.length).filter (fun i => tokenRunRank s i<j+1)=Finset.range s.length := by
        apply Finset.filter_eq_self.mpr
        intro i mem
        exact (rank_real (Finset.mem_range.mp mem)).trans_le (by rw [total_rows];exact bound)
      rw [tokenRunBegin,eq,Finset.card_range]

private theorem row_at (s : W) (pre post : Rows) (x : ParseSymbol) (n j : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    let l:=(expand pre).length
    let i:=l+j
    let q:=pre.length
    i<s.length ∧ tokenRunBegin s q=l ∧ tokenRunBegin s (q+1)=l+n ∧ tokenRunRank s i=q ∧ s[i]?=some x := by
  let l:=(expand pre).length
  have data := (table_rows s).1.symm
  rw [row] at data
  have shape : s=expand pre ++ List.replicate n x ++ expand post := by simpa [expand,List.append_assoc] using data
  have real : l+j<s.length := by rw [shape];simp [l];omega
  have left : tokenRunBegin s pre.length=l := by rw [begins,row,List.take_left]
  have right : tokenRunBegin s (pre.length+1)=l+n := by
    rw [begins,row,List.take_length_add_append]
    simp [expand,l]
  have high := (before real (pre.length+1)).mp (by rw [right];omega)
  have low : pre.length ≤ tokenRunRank s (l+j) := by
    by_contra! less
    have contra := (before real _).mpr less
    rw [left] at contra;omega
  refine ⟨real,left,right,Nat.le_antisymm (Nat.le_of_lt_succ high) low,?_⟩
  change s[l+j]?=some x
  rw [shape,List.append_assoc,List.getElem?_append_right (by omega : (expand pre).length≤l+j),show l+j-(expand pre).length=j by dsimp [l];omega,List.getElem?_append_left (by simpa using h)]
  simp [h]

private theorem at_rank_edge (s : W) {q : ℕ} (h : 0<q) (bound : q≤(parseRuns s).length) :
    0<tokenRunBegin s q ∧ tokenRunBegin s q-1∈layerRunEnds s := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  have size : (layerRunEnds s).length=(parseRuns s).length := by rw [←all_ends,total_rows]
  have ok : z<(layerRunEnds s).length := by omega
  rw [at_end s z ok,Nat.add_sub_cancel]
  exact ⟨by omega,List.getElem_mem ok⟩

private theorem anchored_offset (s : W) (pre post : Rows) (x : ParseSymbol) (n j radius : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    RunBoundaryAnchor s ((expand pre).length+j) radius ↔ j∈offsets n radius := by
  let l:=(expand pre).length
  let i:=l+j
  let q:=pre.length
  have ⟨real,lbound,rbound,_,sym⟩ := row_at s pre post x n j row h
  change i<s.length at real
  change tokenRunBegin s q=l at lbound
  change tokenRunBegin s (q+1)=l+n at rbound
  change s[i]?=some x at sym
  have valid : q+1≤(parseRuns s).length := by rw [row];simp [q]
  have lb : l=0 ∨ s[l-1]?≠s[l]? := by
    by_cases q0 : q=0
    · left; rw [←lbound,q0];simp [tokenRunBegin]
    · right
      have ⟨_,edge⟩ := at_rank_edge s (by omega : 0<q) (by omega)
      rw [lbound] at edge
      obtain ⟨_,ne⟩ := (ends_spec ..).mp edge
      have lp := (at_rank_edge s (by omega : 0<q) (by omega)).1
      rw [lbound] at lp
      simpa only [show l-1+1=l by omega] using ne
  obtain ⟨_,edge⟩ := at_rank_edge s (Nat.zero_lt_succ q) valid
  rw [rbound] at edge
  have ⟨_,ne⟩ := (ends_spec ..).mp edge
  have within (z : ℕ) (lz : l≤z) (uz : z<l+n) : s[z]?=some x := by
    have le := (row_at s pre post x n (z-l) row (by omega)).2.2.2.2
    simpa only [show (expand pre).length+(z-l)=z by change l+(z-l)=z;omega] using le
  have ix : i=l+j := rfl
  change (NearRunStart s i radius ∨ NearRunEnd s i radius) ↔ _
  rw [offset_mem]
  constructor
  · rintro (⟨a,ai,near,_,front,uniform⟩|⟨e,ie,near,et,uniform⟩)
    · have eq : a=l := by
        by_contra miss
        rcases lt_or_gt_of_ne miss with left|right
        · rcases lb with z|diff
          · omega
          · exact diff ((uniform (l-1) (by omega) (by omega)).trans (uniform l (by omega) (by omega)).symm)
        · rcases front with z|diff
          · omega
          · exact diff ((within (a-1) (by omega) (by omega)).trans (within a (by omega) (by omega)).symm)
      exact ⟨h,Or.inl (by omega)⟩
    · have eq : e=l+n-1 := by
        by_contra miss
        rcases lt_or_gt_of_ne miss with left|right
        · have diff := ((ends_spec ..).mp et).2
          exact diff ((within e (by omega) (by omega)).trans (within (e+1) (by omega) (by omega)).symm)
        · exact ne ((uniform (l+n-1) (by omega) (by omega)).trans (uniform (l+n-1+1) (by omega) (by omega)).symm)
      exact ⟨h,Or.inr (by omega)⟩
  · rintro ⟨_,near|near⟩
    · left
      exact ⟨l,by omega,by omega,by rw [within l le_rfl (by omega)];simp,lb,
        fun z lz zi => (within z lz (by omega)).trans sym.symm⟩
    · right
      exact ⟨l+n-1,by omega,by omega,edge,fun z iz ze => (within z (by omega) (by omega)).trans sym.symm⟩

private theorem raw_slice (s A B C : W) (shape : s=A++B++C) (lo hi : ℕ)
    (low : lo=A.length) (up : hi=(A++B).length) :
    frag (fragmentSpelling s) (fragmentSpelling (s.take lo)).length
      (fragmentSpelling (s.take hi)).length=fragmentSpelling B := by
  subst s lo hi
  rw [List.take_left, List.append_assoc,List.take_left]
  simp only [fragmentSpelling,List.flatMap_append,List.length_append,frag,Nat.add_sub_cancel_left,
    List.drop_left,List.take_left]

private theorem row_words (s : W) (pre post : Rows) (x : ParseSymbol) (n j reach : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    runAnchorWords s ((expand pre).length+j) reach =
      (fragmentSpelling (expand (takeLast pre reach)++List.replicate (j+1) x),
       fragmentSpelling (List.replicate (n-(j+1)) x++expand (post.take reach))) := by
  let i:=(expand pre).length+j
  let A:=expand (pre.take (pre.length-reach))
  let B:=expand (takeLast pre reach)
  let C:=List.replicate (j+1) x
  let D:=List.replicate (n-(j+1)) x
  let E:=expand (post.take reach)
  let F:=expand (post.drop reach)
  have pl : expand pre=A++B := by
    have parts := congrArg expand (List.take_append_drop (pre.length-reach) pre)
    simp only [A,B,takeLast,List.take_reverse,List.reverse_reverse,expand,List.flatMap_append] at *
    exact parts.symm
  have ps : expand post=E++F := by
    have parts := congrArg expand (List.take_append_drop reach post)
    simpa only [E,F,expand,List.flatMap_append] using parts.symm
  have mid : List.replicate n x=C++D := by simp [C,D,show j+1+(n-(j+1))=n by omega]
  have sp := (table_rows s).1.symm
  rw [row] at sp
  have base : s=expand pre ++ List.replicate n x ++ expand post := by simpa [expand,List.append_assoc] using sp
  obtain ⟨real,_,_,rank,_⟩ := row_at s pre post x n j row h
  change tokenRunRank s i=pre.length at rank
  obtain ⟨L,R⟩ := limits s i reach real
  rw [rank,begins,row,List.take_append_of_le_length (by omega)] at L
  change localRunLeft s i reach=A.length at L
  rw [limit_total,rank,show pre.length+reach+1=pre.length+(reach+1) by omega,begins,row,List.take_length_add_append,List.take_succ_cons] at R
  change localRunRight s i reach+1=(expand (pre++(x,n)::post.take reach)).length at R
  have endR : localRunRight s i reach+1=(expand pre++List.replicate n x++E).length := by simpa [E,expand,List.append_assoc] using R
  have center : i+1=(A++(B++C)).length := by
    have vol := congrArg List.length pl
    simp only [List.length_append] at vol
    simp [C,i];omega
  have expanded : s=A++B++C++D++E++F := by rw [base,pl,mid,ps];simp only [List.append_assoc]
  have left := raw_slice s A (B++C) (D++E++F) (by simpa only [List.append_assoc] using expanded) _ _ L center
  have right := raw_slice s (A++(B++C)) (D++E) F (by simpa only [List.append_assoc] using expanded) _ _ center
    (by simpa only [pl,mid,List.length_append,Nat.add_assoc] using endR)
  exact Prod.ext left right

private theorem covers_tokens (s : W) (i : ℕ) (valid : i<s.length) :
    ∃ (pre post : Rows) (x : ParseSymbol) (n j : ℕ),
      parseRuns s=pre++(x,n)::post ∧ j<n ∧ i=(expand pre).length+j ∧ pre.length=tokenRunRank s i := by
  let rows:=parseRuns s
  let q:=tokenRunRank s i
  have fit : q<rows.length := by simpa [rows,←total_rows] using rank_real valid
  let pre:=rows.take q
  let post:=rows.drop (q+1)
  have plen : pre.length=q := List.length_take_of_le fit.le
  let row:=rows[q]
  have whole : rows=pre++row::post := by
    have z := List.take_append_drop q rows
    rw [List.drop_eq_getElem_cons fit] at z
    exact z.symm
  have left : tokenRunBegin s q ≤ i := by
    by_contra! h
    exact (Nat.lt_irrefl q) ((before valid q).mp h)
  have right : i<tokenRunBegin s (q+1) := (before valid _).mpr (Nat.lt_succ_self q)
  rw [begins] at left right
  change (expand pre).length ≤ i at left
  have after : (parseRuns s).take (q+1)=pre++[row] := by simp [pre,row,rows,List.take_append_getElem]
  rw [after] at right
  have len : (expand (pre++[row])).length=(expand pre).length+row.2 := by simp [expand]
  rw [len] at right
  exact ⟨pre,post,row.1,row.2,i-(expand pre).length,whole,by omega,by omega,plen⟩

private theorem indexed_entry (s : W) (pre post : Rows) (x : ParseSymbol) (n j alpha reach : ℕ)
    (row : parseRuns s=pre++(x,n)::post) (h : j<n) :
    let i:=(expand pre).length+j
    let words:=runAnchorWords s i reach
    ((j,words.1,words.2)∈rowEntries alpha reach pre (x,n) post ↔ RunBoundaryAnchor s i alpha) ∧
    (∀ L R, (j,L,R)∈rowEntries alpha reach pre (x,n) post → (L,R)=words) := by
  have w := row_words s pre post x n j reach row h
  have a := anchored_offset s pre post x n j alpha row h
  constructor
  · rw [a,rowEntries]
    constructor
    · intro mem
      obtain ⟨i,hit,eq⟩ := List.mem_map.mp mem
      have same := congrArg Prod.fst eq
      change i=j at same
      exact same ▸ hit
    · intro hit
      exact List.mem_map.mpr ⟨j,hit,by rw [w]⟩
  · intro l r mem
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    have same := congrArg Prod.fst eq
    change i=j at same
    subst i
    exact (congrArg Prod.snd eq).symm.trans w.symm

private theorem single_pass (op : FragmentPass) {a b : W} {u v : ℕ} (edit : ParseEdit a b u v) :
    ParseEdit (op.apply a) (op.apply b) (u+2) (v+2) := by
  obtain ⟨p,old,new,s,rfl,rfl,ow,nw⟩ := edit
  have move : ∃ (l r : W), ∀ z : W, ∃ d : W, op.apply (p++z++s)=l++d++r ∧ d.length ≤ z.length+2 := by
    cases op with
    | runs => exact run_context p s
    | half side => exact half_context side p s
  obtain ⟨l,r,split⟩ := move
  obtain ⟨o,oo,ol⟩ := split old
  obtain ⟨n,nn,nl⟩ := split new
  exact ⟨l,o,n,r,oo,nn,by omega,by omega⟩

private theorem path_patch (L K : ℕ → W) (lv z : ℕ) (ops : List FragmentPass)
    (pl : CompressionPath L lv ops) (pk : CompressionPath K lv ops)
    (u v : ℕ) (start : ParseEdit (L lv) (K lv) u v) (fit : z≤ops.length) :
    ParseEdit (L (lv+z)) (K (lv+z)) (u+2*z) (v+2*z) := by
  induction ops generalizing lv z u v with
  | nil =>
    have zero : z=0 := by simpa using fit
    simpa [zero] using start
  | cons op ops ih =>
    cases z with
    | zero => simpa using start
    | succ z =>
      have first := single_pass op start
      rw [←pl.1,←pk.1] at first
      have advanced :=  ih (lv+1) z pl.2 pk.2 _ _ first (by simpa using fit)
      simpa only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using advanced

private theorem one_op (T : List ℕ) (o : Op) (ok : o.Valid T) :
    ParseEdit (T.map ParseSymbol.letter) ((o.apply T).map ParseSymbol.letter) 1 1 := by
  cases o with
  | qry κ P => exact ⟨T.map ParseSymbol.letter,[],[],[],by simp,by simp [Op.apply],by decide,by decide⟩
  | ins i x =>
    refine ⟨(T.take i).map ParseSymbol.letter,[],[ParseSymbol.letter x],(T.drop i).map ParseSymbol.letter,?_,?_,by decide,by simp⟩
    · simp
    · simp [Op.apply]
  | del i =>
    change i<T.length at ok
    refine ⟨(T.take i).map ParseSymbol.letter,[ParseSymbol.letter T[i]],[],(T.drop (i+1)).map ParseSymbol.letter,?_,?_,by simp,by decide⟩
    · have eq := List.take_append_drop i T
      rw [List.drop_eq_getElem_cons ok] at eq
      simpa only [List.map_append,List.map_cons,List.singleton_append,List.append_assoc] using congrArg (List.map ParseSymbol.letter) eq.symm
    · simp [Op.apply,List.eraseIdx_eq_take_drop_succ]

theorem solution (alpha reach : ℕ) :
    (∀ (s : List ParseSymbol) i, i<s.length →
      ∃ (pre post : Rows) (x : ParseSymbol) (n j : ℕ),
        parseRuns s=pre++(x,n)::post ∧ j<n ∧ i=(expand pre).length+j ∧ pre.length=tokenRunRank s i ∧
        ∀ L R, (j,L,R)∈rowEntries alpha reach pre (x,n) post ↔
          RunBoundaryAnchor s i alpha ∧ (L,R)=runAnchorWords s i reach) ∧
    ∀ (T : List ℕ) (o : Op), o.Valid T → ∀ (ops : List FragmentPass) (old new : ℕ → List ParseSymbol),
      CompressionPath old 0 ops → CompressionPath new 0 ops →
      old 0=T.map ParseSymbol.letter → new 0=(o.apply T).map ParseSymbol.letter →
      ∀ level ≤ ops.length,
        ∃ (prefixRows oldRows newRows suffixRows : Rows) (prefixEntries oldEntries newEntries suffixEntries : List Entry),
          parseRuns (old level)=prefixRows++oldRows++suffixRows ∧ parseRuns (new level)=prefixRows++newRows++suffixRows ∧
          oldRows.length≤2*level+3 ∧ newRows.length≤2*level+3 ∧
          catalog (old level) alpha reach=prefixEntries++oldEntries++suffixEntries ∧
          catalog (new level) alpha reach=prefixEntries++newEntries++suffixEntries ∧
          oldEntries.length≤(2*level+3+2*reach)*(2*(alpha+1)) ∧
          newEntries.length≤(2*level+3+2*reach)*(2*(alpha+1)) := by
  constructor
  · intro s i real
    obtain ⟨pre,post,x,n,j,shape,fit,idx,rank⟩ := covers_tokens s i real
    refine ⟨pre,post,x,n,j,shape,fit,idx,rank,?_⟩
    intro L R
    obtain ⟨iffHit,sound⟩ := indexed_entry s pre post x n j alpha reach shape fit
    rw [idx]
    constructor
    · intro entry
      have values := sound L R entry
      exact ⟨iffHit.mp (by simpa [←values] using entry),values⟩
    · rintro ⟨anchor,words⟩
      have take := iffHit.mpr anchor
      simpa only [←words] using take
  · intro T o ok ops L K pl pk e0 k0 z fit
    have ep : ParseEdit (L 0) (K 0) 1 1 := by rw [e0,k0];exact one_op T o ok
    have h := path_patch L K 0 z ops pl pk 1 1 ep fit
    rw [Nat.zero_add] at h
    obtain ⟨p,x,y,s,A,B,px,py⟩ := h
    obtain ⟨rp,rs,split⟩ := rows_gap p s
    obtain ⟨ox,ex,wx⟩ := split x
    obtain ⟨ny,ey,wy⟩ := split y
    obtain ⟨pre,old,new,post,co,cn,lo,ln⟩ := affected alpha reach rp ox ny rs
    refine ⟨rp,ox,ny,rs,pre,old,new,post,by rwa [A],by rwa [B],by omega,by omega,?_,?_,?_,?_⟩
    · simpa only [catalog,A,ex] using co
    · simpa only [catalog,B,ey] using cn
    · exact lo.trans (Nat.mul_le_mul_right _ (by omega))
    · exact ln.trans (Nat.mul_le_mul_right _ (by omega))
