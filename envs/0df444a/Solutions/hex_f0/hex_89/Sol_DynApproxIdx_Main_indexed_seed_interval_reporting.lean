-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_seed_interval_reporting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:25:46.270464+00:00
-- url     : https://prove2.me/submissions/16daa18a-d4e0-42bc-8f17-a2270385db45

import Definitions.hex_53.hex_1d.Def_DynApproxIdx_Main_ReportingIntervals
import Theorems.hex_90.hex_36.Thm_DynApproxIdx_Main_native_rectangle_anchor_trace
import Theorems.hex_87.hex_c2.Thm_DynApproxIdx_Main_clipped_fragment_edge_anchors
import Theorems.hex_05.hex_b5.Thm_DynApproxIdx_Main_indexed_short_window_occurrences
import Theorems.hex_58.hex_fa.Thm_DynApproxIdx_Main_indexed_two_sided_edit_nesting
import Theorems.hex_84.hex_e1.Thm_DynApproxIdx_Main_indexed_two_sided_hamming_nesting

open DynApproxIdx.Main DynApproxIdx.Main.AnchorRect DynApproxIdx.Main.ClippedAnchor
open DynApproxIdx.Main.ReportingIntervals DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE
open PMEdits.Main DynApproxIdx.Main.TerminalPrefixSearch
private abbrev Word:=List ℕ
private abbrev W:=List ParseSymbol
private abbrev hd (x y : Word) := HammingSumset729.Approximation.distance x y
private theorem append_step {u v : ℤ × ℤ} {A : List (ℤ × ℤ)}
    (h : IsAlignment 0 u.1 0 u.2 A) (s : IsStep u v) : IsAlignment 0 v.1 0 v.2 (A ++ [v]) := by
  obtain ⟨hh,hl,hch⟩ := h
  refine ⟨by simp [List.head?_append,hh], by simp [List.getLast?_append], ?_⟩
  apply List.isChain_append.mpr
  refine ⟨hch,by simp,?_⟩
  simpa [hl] using s

private theorem axis_alignment (n m : ℕ) : ∃ A, IsAlignment 0 n 0 m A := by
  have horizontal (n : ℕ) : ∃ A, IsAlignment 0 n 0 0 A := by
    induction n with
    | zero => exact ⟨[(0,0)], by simp [IsAlignment]⟩
    | succ i ih =>
      obtain ⟨A,h⟩ := ih
      exact ⟨_,append_step (u := (i,0)) (v := (↑(i+1 : ℕ),0)) h (Or.inl (by simp))⟩
  induction m with
  | zero => exact horizontal n
  | succ j ih =>
    obtain ⟨A,h⟩ := ih
    exact ⟨_,append_step (u := (n,j)) (v := (n,↑(j+1 : ℕ))) h (Or.inr (Or.inl (by simp)))⟩

private theorem offset_cost (f g : ℤ → ℕ) (u v : ℤ × ℤ) (l : List (ℤ × ℤ))
    (hl : (u::l).getLast? = some v) (hc : (u::l).IsChain IsStep) :
    (v.1-u.1) - (v.2-u.2) ≤ (alnCost f g (u::l) : ℤ) ∧
    (v.2-u.2) - (v.1-u.1) ≤ (alnCost f g (u::l) : ℤ) := by
  induction l generalizing u with
  | nil =>
    have hv : u = v := by simpa using hl
    simp [hv,alnCost,edges]
  | cons w t ih =>
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨left,right⟩ := ih w (by simpa using hl) tail
    have hcst : alnCost f g (u::w::t) = stepCost f g u w + alnCost f g (w::t) := by
      simp [alnCost,edges]
    rw [hcst, Nat.cast_add]
    rcases step with rfl | rfl | rfl
    · simp [stepCost] at *
      omega
    · simp [stepCost] at *
      omega
    · have hpos := Int.natCast_nonneg (stepCost f g u (u.1+1,u.2+1))
      dsimp at *
      omega

private theorem length_bounds (P U : List ℕ) : P.length ≤ U.length + ed P U ∧ U.length ≤ P.length + ed P U := by
  obtain ⟨A,hA⟩ := axis_alignment P.length U.length
  have nonempty : Set.Nonempty {c | ∃ A, IsAlignment 0 P.length 0 U.length A ∧
      alnCost (chars P) (chars U) A = c} := ⟨_,A,hA,rfl⟩
  obtain ⟨A,h,cost⟩ := Nat.sInf_mem nonempty
  change alnCost (chars P) (chars U) A = ed P U at cost
  obtain ⟨hh,hl,hch⟩ := h
  cases A with
  | nil => simp at hh
  | cons z zs =>
    have hz : z = (0,0) := by simpa using hh
    subst z
    have hd := offset_cost (chars P) (chars U) (0,0) (P.length,U.length) zs hl hch
    rw [cost] at hd
    dsimp at hd
    omega

private def fragMatch (k : ℕ) (P U : List ℕ) : QKind → Prop
  | .oneE | .allE => ed P U ≤ k
  | .oneH | .allH => U.length = P.length ∧ HammingSumset729.Approximation.distance P U ≤ k

private theorem match_length {k : ℕ} {P U : List ℕ} {κ : QKind} (h : fragMatch k P U κ) :
    P.length ≤ U.length+k ∧ U.length ≤ P.length+k := by
  have gap := length_bounds P U
  cases κ <;> simp only [fragMatch] at h <;> omega

private theorem frag_length (T : List ℕ) (a b : ℕ) (h : b ≤ T.length) :
    (frag T a b).length = b - a := by
  simp [frag]
  omega

private theorem present {k a : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ queryPositions k P T κ ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ fragMatch k P (frag T a b) κ := by
  have edit : a ∈ Occ k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ ed P (frag T a b) ≤ k :=
    ⟨fun h => h.2, fun ⟨b,ha,hb,h⟩ => ⟨ha.trans hb,b,ha,hb,h⟩⟩
  have ham : a ∈ OccH k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧
      (frag T a b).length = P.length ∧ HammingSumset729.Approximation.distance P (frag T a b) ≤ k := by
    constructor
    · rintro ⟨hlen,hd⟩
      exact ⟨_,Nat.le_add_right a P.length,hlen,by rw [frag_length T _ _ hlen]; omega,hd⟩
    · rintro ⟨b,ha,hb,hl,hr⟩
      rw [frag_length _ _ _ hb] at hl
      have beq : b = a + P.length := by omega
      exact ⟨beq ▸ hb,beq ▸ hr⟩
  cases κ with
  | oneE | allE => exact edit
  | oneH | allH => exact ham

private theorem true_mem {k a : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ occurrenceStarts k P T κ ↔ a ∈ queryPositions k P T κ := by
  classical
  simp only [occurrenceStarts, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨b,ha,hb,_⟩ := present.mp h
  omega

private theorem frag_nested (T : List ℕ) (lo hi x y : ℕ)
    (hy : y ≤ (frag T lo hi).length) :
    frag (frag T lo hi) x y = frag T (lo+x) (lo+y) := by
  simp only [frag, List.drop_take, List.take_take, List.drop_drop, Nat.add_sub_add_left]
  simp only [frag, List.length_take, List.length_drop] at hy
  rw [min_eq_left (by omega)]

private theorem window_mem {k a lo hi : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ windowStarts k P T κ lo hi ↔
      ∃ b, lo ≤ a ∧ a ≤ b ∧ b ≤ min hi T.length ∧ fragMatch k P (frag T a b) κ := by
  classical
  by_cases rangeValid : lo ≤ T.length ∧ lo ≤ hi
  · rw [windowStarts,if_pos rangeValid]
    constructor
    · intro hm
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨y,hxy,hy,hit⟩ := present.mp (true_mem.mp hx)
      have := frag_nested T lo hi x y hy
      rw [this] at hit
      simp only [frag,List.length_take,List.length_drop] at hy
      exact ⟨lo+y,by omega,by omega,by omega,hit⟩
    · rintro ⟨b,hlo,hab,hb,hit⟩
      have bly : b-lo ≤ (frag T lo hi).length := by simp [frag]; omega
      apply Finset.mem_image.mpr
      refine ⟨a-lo,true_mem.mpr (present.mpr ⟨b-lo,by omega,bly,?_⟩),by omega⟩
      rw [frag_nested T lo hi (a-lo) (b-lo) bly, Nat.add_sub_of_le hlo, Nat.add_sub_of_le (hlo.trans hab)]
      exact hit
  · rw [windowStarts, if_neg rangeValid]
    simp only [Finset.notMem_empty, false_iff, not_exists]
    intro b ⟨hla,hab,hb,_⟩
    omega

private def prefixes (κ : QKind) (k : ℕ) (P L Q R : Word) :=
  ∃ x≤L.length, ∃ y≤R.length, pairMatch κ k P (L.take x) Q (R.take y)

private theorem rectangle_semantics (κ : QKind) (k : ℕ) (P : Word) (p t : W) (alpha reach slot id : ℕ) :
    id∈queryAt κ k P p t alpha reach slot ↔
      id∈ids t alpha ∧ prefixes κ k (P.take (splitAtSlot p alpha slot)).reverse (runAnchorWords t id reach).1.reverse
        (P.drop (splitAtSlot p alpha slot)) (runAnchorWords t id reach).2 := by
  let db:=ids t alpha
  let left:=fun i => (runAnchorWords t i reach).1.reverse
  let right:=fun i => (runAnchorWords t i reach).2
  let a:=(P.take (splitAtSlot p alpha slot)).reverse
  let b:=P.drop (splitAtSlot p alpha slot)
  have unique : db.Nodup := by
    classical
    exact Finset.nodup_toList _
  have la : a.length ≤ P.length := by simp [a]
  have lb : b.length ≤ P.length := by simp [b]
  have H (kind : QKind) (iskind : kind=.oneH ∨ kind=.allH) :
      id∈queryAt kind k P p t alpha reach slot ↔ id∈db ∧ prefixes kind k a (left id) b (right id) := by
    have spec := (indexed_two_sided_hamming_nesting db unique Set.univ left right P.length k a b la lb).1 id
    have equivalence : prefixes kind k a (left id) b (right id) ↔
        a.length ≤ (left id).length ∧ b.length ≤ (right id).length ∧
        hd a ((left id).take a.length)+hd b ((right id).take b.length) ≤ k := by
      constructor
      · rintro ⟨l,lf,r,rf,matched⟩
        have good : ((left id).take l).length=a.length ∧ ((right id).take r).length=b.length ∧
            hd a ((left id).take l)+hd b ((right id).take r) ≤ k := by rcases iskind with rfl|rfl <;> exact matched
        rw [List.length_take_of_le lf,List.length_take_of_le rf] at good
        obtain ⟨rfl,rfl,good⟩ := good
        exact ⟨lf,rf,good⟩
      · rintro ⟨l,r,good⟩
        refine ⟨a.length,l,b.length,r,?_⟩
        rcases iskind with rfl|rfl <;> exact ⟨List.length_take_of_le l,List.length_take_of_le r,good⟩
    rw [equivalence]
    rcases iskind with rfl|rfl <;> simpa only [queryAt,Set.mem_univ,true_and] using spec
  cases κ with
  | oneH => exact H _ (Or.inl rfl)
  | allH => exact H _ (Or.inr rfl)
  | oneE | allE =>
    have spec := (indexed_two_sided_edit_nesting db unique Set.univ left right P.length k a b la lb).1 id
    simpa only [queryAt,prefixes,pairMatch,Set.mem_univ,true_and] using spec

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


private theorem record_mem (κ : QKind) (k v : ℕ) (P : Word) (p t : W) (alpha reach : ℕ) (r : SplitRecord) :
    r∈records κ k v P p t alpha reach ↔ ∃ slot<(slots p alpha).length, ∃ id∈queryAt κ k P p t alpha reach slot,
      r=(slot,v,rawBoundary t (id+1)) := by
  classical
  simp only [records,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨slot,ok,id,⟨_,hit⟩,eq⟩
    exact ⟨slot,ok,id,hit,eq.symm⟩
  · rintro ⟨slot,ok,id,hit,eq⟩
    exact ⟨slot,ok,id,⟨((rectangle_semantics ..).mp hit).1,hit⟩,eq.symm⟩


private theorem sorted_probe (a : AnchorTrace) (lo hi : ℕ) :
    let arr:=seedArray a
    ((seedProbe arr lo hi).1=true ↔ ∃ z∈a.seeds, lo ≤ z ∧ z ≤ hi) ∧
    (seedProbe arr lo hi).2.length ≤ Nat.clog 2 (a.seeds.card+1) := by
  let L:=a.seeds.sort (· ≤ ·)
  let K:=L.toArray
  have monot := List.pairwise_iff_getElem.mp (a.seeds.pairwise_sort (· ≤ ·))
  let below:=(Finset.range K.size).filter (fun i => (K[i]?.getD 0)<lo)
  let q:=below.card
  have cap : q ≤ K.size := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
  have val (i : ℕ) (ok : i<K.size) : K[i]?.getD 0=L[i]'(by simpa [K] using ok) := by
    have hi : i<L.length := by simpa [K] using ok
    simp [K,hi]
  have ord (i j : ℕ) (le : i ≤ j) (valid : j<K.size) : K[i]?.getD 0 ≤ K[j]?.getD 0 := by
    obtain eq|lt := le.eq_or_lt
    · simp [eq]
    · rw [val _ (by omega),val _ valid]
      exact monot i j _ _ lt
  have prefixRank (i : ℕ) (ok : i<K.size) : i<q ↔ K[i]?.getD 0<lo := by
    constructor
    · intro before
      by_contra! h
      have sub : below ⊆ Finset.range i := by
        intro j mem
        obtain ⟨jok,low⟩ := Finset.mem_filter.mp mem
        apply Finset.mem_range.mpr
        by_contra! rev
        have ordering := ord i j rev (Finset.mem_range.mp jok)
        omega
      have small := Finset.card_le_card sub
      rw [Finset.card_range] at small
      change q ≤ i at small;omega
    · intro belowI
      have sub : Finset.range (i+1) ⊆ below := by
        intro j mem
        have le : j ≤ i := by have m:=Finset.mem_range.mp mem;omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(ord j i le ok).trans_lt belowI⟩
      have big := Finset.card_le_card sub
      rw [Finset.card_range] at big;exact big
  let test:=fun (i : ℕ) => decide (lo ≤ K[i]?.getD 0)
  have fbound : K.size<2^Nat.clog 2 (K.size+1) := (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨whereAt,time,_⟩ := seek_spec (Nat.clog 2 (K.size+1)) 0 K.size q test fbound (by omega) (by omega)
    (fun i _ high => by have cut:=prefixRank i (by omega);simp [test];omega)
  have siz : K.size=a.seeds.card := by simp [K,L]
  refine ⟨?_,by change (TerminalPrefixSearch.seek _ _ _ test).2.length ≤ _;rwa [←siz]⟩
  change (K[(TerminalPrefixSearch.seek (Nat.clog 2 (K.size+1)) 0 K.size test).1]?).any _=true ↔ _
  rw [whereAt]
  constructor
  · intro yes
    obtain ⟨z,mem,good⟩ := (Option.any_eq_true _ _).mp yes
    obtain ⟨ok,eq⟩ := Array.getElem?_eq_some_iff.mp mem
    have inL : z∈L := eq ▸ List.getElem_mem (l:=L) (by simpa [K] using ok)
    exact ⟨z,by simpa [L] using inL,by simpa using good⟩
  · rintro ⟨z,m,lb,ub⟩
    obtain ⟨j,jok,eq⟩ := List.mem_iff_getElem.mp (show z∈L by simpa [L] using m)
    have jk : j<K.size := by simpa [K] using jok
    have zv : K[j]?.getD 0=z := (val _ jk).trans eq
    have low := prefixRank j jk
    have qj : q ≤ j := by omega
    have qk : q<K.size := by omega
    have lower := prefixRank q qk
    have upper := ord q j qj jk
    rw [Array.getElem?_eq_getElem qk]
    simp only [Option.any_some,decide_eq_true_eq]
    have actual : (K[q]?.getD 0)=K[q] := by simp [qk]
    omega

private theorem id_mem (t : W) (alpha i : ℕ) :
    i∈ids t alpha ↔ i<t.length ∧ RunBoundaryAnchor t i alpha := by
  classical
  simp [ids]

private theorem option_edge (p t : W) (h a r k lo hi x c j : ℕ) (cutSlot : j<(slots p a).length)
    (edge : c∈centers t h a r) (start : searchLo (splitAtSlot p a j) c k ≤ x)
    (cap : x-searchLo (splitAtSlot p a j) c k ≤ 4*k) :
    lo+x∈options (splitWords p a) t h a r k lo hi := by
  unfold options nearby
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨c,edge,List.mem_flatMap.mpr ⟨splitAtSlot p a j,List.mem_map.mpr ⟨j,List.mem_range.mpr cutSlot,rfl⟩,?_⟩⟩
  exact List.mem_map.mpr ⟨x-searchLo (splitAtSlot p a j) c k,List.mem_range.mpr (by omega),by omega⟩

private theorem option_tail (cuts : List ℕ) (t : W) (h alpha r k lo hi x : ℕ)
    (right : x ≤ hi) (late : hi ≤ x+2*k) : x∈options cuts t h alpha r k lo hi := by
  unfold options nearby
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨x-(hi-2*k),List.mem_range.mpr (by omega),by omega⟩

private theorem trial_length (p t : W) (h a r k lo hi : ℕ) :
    (options (splitWords p a) t h a r k lo hi).length =
       (centers t h a r).length*(slots p a).length*(4*k+1)+(2*k+1) := by
  have flat (f : ℕ→List ℕ) (n : ℕ) (all : ∀ i,(f i).length=n) (xs : List ℕ) : (xs.flatMap f).length=xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,all,ih,List.length_cons,Nat.add_mul,Nat.one_mul];omega
  unfold options nearby
  rw [List.length_append,List.length_map,List.length_range,
    flat _ ((slots p a).length*(4*k+1)) (by intro c;rw [flat _ (4*k+1) (by intro q;simp)];simp [splitWords])]
  simp [Nat.mul_assoc]

private theorem transport_seeds (κ : QKind) (k v alpha reach lo hi e : ℕ) (P T : Word) (p t s : W)
    (hk : k<P.length) (le : lo ≤ e) (et : e ≤ T.length)
    (core : ∀ i<s.length, RunBoundaryAnchor s i alpha → endpoint s i ∈ centers s v alpha reach ∨
      ∃ j<t.length, RunBoundaryAnchor t j alpha ∧ endpoint t j=lo+endpoint s i ∧ runAnchorWords t j reach=runAnchorWords s i reach) :
    let V:=frag T lo e
    ∀ x∈(AnchorRect.trace κ k v P V p s alpha reach).seeds,
      lo+x∈(AnchorRect.trace κ k v P T p t alpha reach).seeds ∨ lo+x∈options (splitWords p alpha) s v alpha reach k lo hi := by
  classical
  let V:=frag T lo e
  dsimp only
  intro x mem
  obtain ⟨rec,record,hit⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨j,jok,id,found,rfl⟩ := (record_mem ..).mp record
  let cut:=splitAtSlot p alpha j
  let c:=endpoint s id
  change x∈shortHits κ k P V cut c at hit
  obtain ⟨b,left,xb,endCap,hitP⟩ := window_mem.mp hit
  have lenV : V.length=e-lo := frag_length T lo e et
  have bl : b ≤ V.length := by omega
  have wh : b ≤ searchHi P.length cut c k := by omega
  have need := match_length hitP
  rw [frag_length V x b bl] at need
  have trueHit := (rectangle_semantics ..).mp found
  obtain ⟨idok,enabled⟩ := (id_mem ..).mp trueHit.1
  rcases core id idok enabled with edge|⟨oid,valid,eligible,raw,words⟩
  · right
    have cap : x-searchLo cut c k ≤ 4*k := by
      dsimp [searchHi] at wh
      dsimp [searchLo] at left ⊢
      omega
    exact option_edge p s v alpha reach k lo hi x c j jok edge left cap
  · left
    have reused : oid∈queryAt κ k P p t alpha reach j := by
      apply (rectangle_semantics ..).mpr
      exact ⟨(id_mem ..).mpr ⟨valid,eligible⟩,by rw [words];exact trueHit.2⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(j,v,endpoint t oid),(record_mem ..).mpr ⟨j,jok,oid,reused,rfl⟩,?_⟩
    change lo+x∈shortHits κ k P T cut (endpoint t oid)
    rw [raw]
    apply window_mem.mpr
    refine ⟨lo+b,?_,by omega,?_,?_⟩
    · change searchLo cut (lo+c) k ≤ lo+x
      dsimp [searchLo] at left ⊢;omega
    · change lo+b ≤ min (searchHi P.length cut (lo+c) k) T.length
      dsimp [searchHi] at wh ⊢;omega
    · exact (frag_nested T lo e x b bl) ▸ hitP

private theorem direct_spec (ops : List FragmentPass) (P T : Word) (κ : QKind) (k a : ℕ)
    (hard : k<P.length) (names : List ParseSymbol)
    (cp : ∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names)
    (ct : ∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) :
    direct κ (encode names (build (P.map ParseSymbol.letter) ops)) (encode names (build (T.map ParseSymbol.letter) ops))
      P.length T.length k a=true ↔ a∈queryPositions k P T κ := by
  obtain ⟨_,correct,_,_,_⟩ := indexed_short_window_occurrences ops P T k a (a+P.length+k) κ hard (by omega) names cp ct
  rw [direct,List.contains_iff_mem,←List.mem_toFinset,correct,window_mem,present]
  constructor
  · rintro ⟨b,_,ab,be,good⟩
    exact ⟨b,ab,by omega,good⟩
  · rintro ⟨b,ab,bt,good⟩
    have len := match_length good
    rw [frag_length T _ _ bt] at len
    exact ⟨b,le_rfl,ab,by omega,good⟩

private theorem search_interval (κ : QKind) (k v alpha reach lo hi : ℕ) (P T : Word) (A B : NamedIndex)
    (p g loc : W) (hk : k<P.length) (ok : lo ≤ hi) (high : hi ≤ T.length)
    (correct : ∀ a,direct κ A B P.length T.length k a=true ↔ a∈queryPositions k P T κ)
    (globalSpec : Result κ k P T (AnchorRect.trace κ k v P T p g alpha reach))
    (localSpec : let V:=frag T lo (min T.length (hi+(P.length-k)))
                 Result κ k P V (AnchorRect.trace κ k v P V p loc alpha reach))
    (core : ∀ i<loc.length,RunBoundaryAnchor loc i alpha → endpoint loc i∈centers loc v alpha reach ∨
      ∃ j<g.length,RunBoundaryAnchor g j alpha ∧ endpoint g j=lo+endpoint loc i ∧ runAnchorWords g j reach=runAnchorWords loc i reach) :
    let tr:=AnchorRect.trace κ k v P T p g alpha reach
    ReportingIntervals.check κ A B P.length T.length (seedArray tr) (splitWords p alpha) loc v alpha reach k lo hi=true ↔
      ∃ a∈queryPositions k P T κ, lo ≤ a ∧ a ≤ hi := by
  let e:=min T.length (hi+(P.length-k))
  let V:=frag T lo e
  let gr:=AnchorRect.trace κ k v P T p g alpha reach
  let sr:=AnchorRect.trace κ k v P V p loc alpha reach
  let candidates:=options (splitWords p alpha) loc v alpha reach k lo hi
  have cap : e ≤ T.length := min_le_left _ _
  have floor : lo ≤ e := by dsimp [e];omega
  have Vl : V.length=e-lo := frag_length T lo e cap
  have se : sr.seeds.Nonempty ↔ (occurrenceStarts k P V κ).Nonempty := localSpec.2.2.2.2.2.2.2.2.1
  have globalHits := globalSpec.2.1.seeds_sound
  have localHits := localSpec.2.1.seeds_sound
  have probe := (sorted_probe gr lo hi).1
  change ((seedProbe (seedArray gr) lo hi).1 || candidates.any (fun a => decide (lo ≤ a ∧ a ≤ hi) && direct κ A B P.length T.length k a)) = true ↔ _
  rw [Bool.or_eq_true,List.any_eq_true]
  constructor
  · rintro (seed|⟨a,_,yes⟩)
    · obtain ⟨a,se,lr⟩ := probe.mp seed
      exact ⟨a,true_mem.mp (globalHits se),lr⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
      exact ⟨a,(correct a).mp yes.2,yes.1⟩
  · rintro ⟨a,active,la,ah⟩
    have collect (y : ℕ) (mem : y∈candidates) (ly : lo ≤ y) (yh : y ≤ hi) (yes : y∈queryPositions k P T κ) :
        ∃ x∈candidates, (decide (lo ≤ x ∧ x ≤ hi) && direct κ A B P.length T.length k x)=true :=
      ⟨y,mem,by simp [ly,yh,(correct y).mpr yes]⟩
    obtain ⟨b,ab,bt,hit⟩ := present.mp active
    by_cases inside : b ≤ e
    · have be : b-lo ≤ V.length := by omega
      have aIn : a-lo∈occurrenceStarts k P V κ := by
        apply true_mem.mpr (present.mpr ⟨b-lo,by omega,be,?_⟩)
        rw [show frag V (a-lo) (b-lo)=frag T a b by
          simpa only [Nat.add_sub_of_le la,Nat.add_sub_of_le (la.trans ab)] using frag_nested T lo e (a-lo) (b-lo) be]
        exact hit
      obtain ⟨z,seed⟩ := se.mpr ⟨_,aIn⟩
      obtain ⟨b',zb,bf,zh⟩ := present.mp (true_mem.mp (localHits seed))
      change b' ≤ V.length at bf
      have lower := match_length zh
      rw [frag_length V z b' bf] at lower
      have endHint : e ≤ hi+(P.length-k) := min_le_right _ _
      have zl : lo ≤ lo+z := by omega
      have zu : lo+z ≤ hi := by omega
      have global : lo+z∈queryPositions k P T κ := by
        apply present.mpr ⟨lo+b',by omega,by omega,?_⟩
        exact (frag_nested T lo e z b' bf) ▸ zh
      rcases transport_seeds κ k v alpha reach lo hi e P T p g loc hk floor cap core z seed with old|boundary
      · exact Or.inl (probe.mpr ⟨_,old,zl,zu⟩)
      · exact Or.inr (collect _ boundary zl zu global)
    · have gap := match_length hit
      rw [frag_length T _ _ bt] at gap
      have late : hi ≤ a+2*k := by dsimp [e] at inside;omega
      exact Or.inr (collect _ (option_tail _ _ _ _ _ _ _ hi a ah late) la ah active)

private theorem interval_correct (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      PatternRun P k ops layer alpha ω steps qs I v ∧
      ∀ (T : List ℕ) (TL : ℕ → List ParseSymbol), CompressionPath TL 0 ops →
        TL 0=T.map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        ∀ (names : List ParseSymbol), (∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names) →
          (∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) →
        let p:=layer v
        let globalTrace:=AnchorRect.trace κ k v P T p (TL v) alpha reach
        let keys:=seedArray globalTrace
        let cuts:=splitWords p alpha
        let A:=encode names (build (P.map ParseSymbol.letter) ops)
        let B:=encode names (build (T.map ParseSymbol.letter) ops)
        ∀ lo hi, lo ≤ hi → hi ≤ T.length →
          let e:=min T.length (hi+(P.length-k))
          let V:=frag T lo e
          ∀ localLayer : ℕ → List ParseSymbol, CompressionPath localLayer 0 ops →
            localLayer 0=V.map ParseSymbol.letter → (localLayer ops.length).length ≤ 1 →
            (ReportingIntervals.check κ A B P.length T.length keys cuts (localLayer v) v alpha reach k lo hi=true ↔
              ∃ a∈queryPositions k P T κ, lo ≤ a ∧ a ≤ hi) ∧
            (seedProbe keys lo hi).2.length ≤ Nat.clog 2 (globalTrace.seeds.card+1) ∧
            (options cuts (localLayer v) v alpha reach k lo hi).length ≤
              (2*(v+reach+1))*(2*(alpha+1))*cuts.length*(4*k+1)+(2*k+1) := by
  let lam:=max 1 ops.length
  let cap:=5*k*lam
  let beta:=(cap+k)*(2*ops.length+1)+k
  let alpha:=beta+13*k+2
  let reach:=cap*(2*ops.length+1)+2*beta
  obtain ⟨step,qs,I,v,pattern,run⟩ := native_rectangle_anchor_trace P k ops layer hk hm path base finished w width ω κ
  refine ⟨step,qs,I,v,pattern,?_⟩
  intro T TL tp t0 tf names cnP cnT
  dsimp only
  intro lo hi low high LL lp l0 lf
  let e:=min T.length (hi+(P.length-k))
  let V:=frag T lo e
  let g:=AnchorRect.trace κ k v P T (layer v) (TL v) alpha reach
  have et : e ≤ T.length := min_le_left _ _
  have le : lo ≤ e := by dsimp [e];omega
  have loc : T=T.take lo++V++T.drop e := by
    have eq := List.take_append_drop (e-lo) (T.drop lo)
    rw [List.drop_drop,show lo+(e-lo)=e by omega] at eq
    change T=T.take lo++(T.drop lo).take (e-lo)++T.drop e
    rw [List.append_assoc,eq,List.take_append_drop]
  have pre : (T.take lo).length=lo := List.length_take_of_le (by omega)
  have lim : v ≤ ops.length := pattern.2.2.2.2.2.2.1
  have ⟨count,edges⟩ := clipped_fragment_edge_anchors v alpha reach ops (T.take lo) V (T.drop e) TL LL tp lp (by rw [←loc];exact t0) l0 lim
  rw [pre] at edges
  refine ⟨search_interval κ k v alpha reach lo hi P T _ _ (layer v) (TL v) (LL v) hm low high
    (fun z => direct_spec ops P T κ k z hm names cnP cnT) (run T TL tp t0 tf) (run V LL lp l0 lf) edges,(sorted_probe g lo hi).2,?_⟩
  rw [trial_length]
  have ic := Nat.mul_le_mul_right (4*k+1) (Nat.mul_le_mul_right (slots (layer v) alpha).length count)
  simpa only [splitWords,List.length_map,List.length_range] using Nat.add_le_add_right ic (2*k+1)

private def RangeOK (S : Set ℕ) (test : ℕ→ℕ→Bool) (lo width : ℕ) :=
  ∀ a b, lo ≤ a → a ≤ b → b < lo+width → (test a b=true ↔ ∃ z∈S, a ≤ z ∧ z ≤ b)

private theorem divided (S : Set ℕ) (test : ℕ→ℕ→Bool) (fuel lo width : ℕ)
    (room : width ≤ 2^fuel) (exactTest : RangeOK S test lo width) :
    let R:=bisect test fuel lo width
    R.1.Nodup ∧ (∀ x, x∈R.1 ↔ x∈S ∧ lo ≤ x ∧ x<lo+width) ∧ R.2 ≤ 1+2*fuel*R.1.length := by
  induction fuel generalizing lo width with
  | zero =>
    by_cases empty : width=0
    · simp [bisect,empty]
    · have one : width=1 := by simp at room;omega
      subst width
      have valid := exactTest lo lo le_rfl le_rfl (by omega)
      by_cases good : test lo lo=true
      · obtain ⟨y,mem,left,right⟩ := valid.mp good
        have same : y=lo := by omega
        subst y
        simp [bisect,good]
        intro x
        constructor
        · intro e; exact ⟨e ▸ mem,by omega,by omega⟩
        · rintro ⟨_,l,h⟩;omega
      · simp [bisect,good]
        intro x mem l
        by_contra! contra
        exact good (valid.mpr ⟨x,mem,l,by omega⟩)
  | succ f ih =>
    by_cases empty : width=0
    · simp [bisect,empty]
    · have close := exactTest lo (lo+(width-1)) le_rfl (by omega) (by omega)
      by_cases used : test lo (lo+(width-1))=true
      · obtain ⟨y,sy,yl,yu⟩ := close.mp used
        by_cases one : width=1
        · subst width
          have same : y=lo := by omega
          subst y
          have expect : test lo lo=true := by simpa using used
          simp [bisect,expect]
          intro x
          constructor
          · intro e;exact ⟨e ▸ sy,by omega,by omega⟩
          · rintro ⟨_,l,h⟩;omega
        · let d:=width/2
          have edge : lo+d+(width-d)=lo+width := by dsimp [d];omega
          have powers := room
          rw [pow_succ] at powers
          obtain ⟨du,dx,dc⟩ := ih lo d (by dsimp [d];omega) (fun a b l r e => exactTest a b l r (by dsimp [d] at e;omega))
          obtain ⟨vu,vx,vc⟩ := ih (lo+d) (width-d) (by dsimp [d];omega) (fun a b l r e => exactTest a b (by omega) r (by omega))
          let U:=bisect test f lo d
          let V:=bisect test f (lo+d) (width-d)
          have returned x : x∈U.1++V.1 ↔ x∈S ∧ lo ≤ x ∧ x<lo+width := by
            rw [List.mem_append,dx,vx,edge]
            constructor
            · rintro (⟨s,l,h⟩|⟨s,l,h⟩) <;> exact ⟨s,by omega,by omega⟩
            · rintro ⟨s,l,h⟩
              by_cases small : x<lo+d
              · exact Or.inl ⟨s,l,small⟩
              · exact Or.inr ⟨s,by omega,h⟩
          have visited : 0<(U.1++V.1).length := List.length_pos_of_mem ((returned y).mpr ⟨sy,yl,by omega⟩)
          rw [bisect,if_neg empty,if_pos used,if_neg one]
          change (U.1++V.1).Nodup ∧ (∀ x, x∈U.1++V.1 ↔ _) ∧ 1+U.2+V.2 ≤ 1+2*(f+1)*(U.1++V.1).length
          refine ⟨du.append vu (List.disjoint_left.mpr (fun x hx outside => ?_)),returned,?_⟩
          · have left := (dx x).mp hx
            have right := (vx x).mp outside
            omega
          · change U.2 ≤ 1+2*f*U.1.length at dc
            change V.2 ≤ 1+2*f*V.1.length at vc
            rw [List.length_append] at visited ⊢
            nlinarith
      · rw [bisect,if_neg empty,if_neg used]
        refine ⟨by simp,?_,by simp⟩
        intro x
        simp only [List.not_mem_nil,false_iff,not_and]
        intro mem l h
        exact used (close.mpr ⟨x,mem,l,by omega⟩)
theorem solution (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      PatternRun P k ops layer alpha ω steps qs I v ∧
      ∀ (T : List ℕ) (TL : ℕ → List ParseSymbol), CompressionPath TL 0 ops →
        TL 0=T.map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        ∀ (names : List ParseSymbol), (∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names) →
          (∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) →
        let p:=layer v
        let globalTrace:=AnchorRect.trace κ k v P T p (TL v) alpha reach
        let keys:=seedArray globalTrace
        let cuts:=splitWords p alpha
        let A:=encode names (build (P.map ParseSymbol.letter) ops)
        let B:=encode names (build (T.map ParseSymbol.letter) ops)
        (∀ lo hi, lo ≤ hi → hi ≤ T.length →
          let e:=min T.length (hi+(P.length-k))
          let V:=frag T lo e
          ∀ localLayer : ℕ → List ParseSymbol, CompressionPath localLayer 0 ops →
            localLayer 0=V.map ParseSymbol.letter → (localLayer ops.length).length ≤ 1 →
            (ReportingIntervals.check κ A B P.length T.length keys cuts (localLayer v) v alpha reach k lo hi=true ↔
              ∃ a∈queryPositions k P T κ, lo ≤ a ∧ a ≤ hi) ∧
            (seedProbe keys lo hi).2.length ≤ Nat.clog 2 (globalTrace.seeds.card+1) ∧
            (options cuts (localLayer v) v alpha reach k lo hi).length ≤
              (2*(v+reach+1))*(2*(alpha+1))*cuts.length*(4*k+1)+(2*k+1)) ∧
        ∀ pieces : ℕ → ℕ → ℕ → List ParseSymbol,
          (∀ lo hi, lo ≤ hi → hi ≤ T.length →
            let V:=frag T lo (min T.length (hi+(P.length-k)))
            CompressionPath (pieces lo hi) 0 ops ∧ pieces lo hi 0=V.map ParseSymbol.letter ∧
              (pieces lo hi ops.length).length ≤ 1) →
          let test:=fun lo hi => ReportingIntervals.check κ A B P.length T.length keys cuts (pieces lo hi v) v alpha reach k lo hi
          let result:=bisect test (Nat.clog 2 (T.length+1)) 0 (T.length+1)
          result.1.Nodup ∧ (∀ x, x∈result.1 ↔ x∈queryPositions k P T κ) ∧
            result.2 ≤ 1+2*Nat.clog 2 (T.length+1)*result.1.length := by
  let lam:=max 1 ops.length
  let cap:=5*k*lam
  let beta:=(cap+k)*(2*ops.length+1)+k
  let alpha:=beta+13*k+2
  let reach:=cap*(2*ops.length+1)+2*beta
  obtain ⟨step,qs,I,v,pattern,run⟩ := interval_correct P k ops layer hk hm path base finished w width ω κ
  refine ⟨step,qs,I,v,pattern,?_⟩
  intro T TL tp t0 tf names cnP cnT
  dsimp only
  have certified := run T TL tp t0 tf names cnP cnT
  refine ⟨certified,?_⟩
  intro pieces verified
  let tr:=AnchorRect.trace κ k v P T (layer v) (TL v) alpha reach
  let A:=encode names (build (P.map ParseSymbol.letter) ops)
  let B:=encode names (build (T.map ParseSymbol.letter) ops)
  let test:=fun lo hi => ReportingIntervals.check κ A B P.length T.length (seedArray tr) (splitWords (layer v) alpha)
        (pieces lo hi v) v alpha reach k lo hi
  have contract : RangeOK (queryPositions k P T κ) test 0 (T.length+1) := by
    intro lo hi _ lh last
    have top : hi ≤ T.length := by omega
    obtain ⟨lp,l0,lf⟩ := verified lo hi lh top
    exact (certified lo hi lh top (pieces lo hi) lp l0 lf).1
  obtain ⟨nd,full,count⟩ := divided (queryPositions k P T κ) test (Nat.clog 2 (T.length+1)) 0 (T.length+1)
    (Nat.le_pow_clog (by decide) _) contract
  refine ⟨nd,?_,count⟩
  intro x
  rw [full]
  refine ⟨And.left,fun yes => ⟨yes,by omega,?_⟩⟩
  obtain ⟨b,xb,bt,_⟩ := present.mp yes
  omega
