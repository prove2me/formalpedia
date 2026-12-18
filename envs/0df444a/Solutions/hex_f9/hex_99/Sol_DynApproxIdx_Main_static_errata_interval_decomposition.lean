-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_interval_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T09:30:09.464083+00:00
-- url     : https://prove2.me/submissions/cae6eebf-23cf-40e1-8c60-e94c819c5e78

import Definitions.hex_6e.hex_a5.Def_DynApproxIdx_Main_StaticIntervalLayout
set_option autoImplicit false
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix

private theorem reports_cons_same (k a : ℕ) (p s : Word) :
    reports k (a::p) (a::s) = reports k p s := by
  cases k <;> rw [reports, reports] <;> simp [strip]

private theorem tied_eq (k : ℕ) (p s : Word) : tied k p s = reports (k+1) p s := by
  cases p with
  | nil => rw [reports]; simp [tied,strip]
  | cons x p =>
    cases s with
    | nil => rw [reports]; simp [tied,strip]
    | cons y s =>
      by_cases h : x = y
      · subst y
        rw [reports_cons_same]
        simp [tied]
      · rw [reports]
        simp [strip, tied, h]

private theorem copies_cons_same (a : ℕ) (r s : Word) :
    copies (a::r) (a::s) = (copies r s).map (List.cons a) := by
  simp [copies, lcp, Nat.add_comm 1]
  cases r.drop (lcp r s) <;> cases s.drop (lcp r s) <;> rfl

private theorem patterns_cons_same (a : ℕ) (r p : Word) :
    patterns (a::r) (a::p) = (patterns r p).map (List.cons a) := by
  simp [patterns, lcp, Nat.add_comm 1]
  cases r.drop (lcp r p) <;> cases p.drop (lcp r p) <;> rfl

private theorem dispatch_cons_same (k a : ℕ) (r p s : Word) :
    dispatch k (a::r) (a::p) (a::s) = dispatch k r p s := by
  simp [dispatch, copies_cons_same, patterns_cons_same, lcp, Nat.add_comm 1,
    Function.comp_def, reports_cons_same]

theorem DynApproxIdx.Main.errata_greedy_divergence_dispatch (k : ℕ) (reference pattern text : Word) :
    dispatch k reference pattern text = reports (k+1) pattern text := by
  induction reference generalizing pattern text with
  | nil => simp [dispatch, lcp, tied_eq]
  | cons b r ih =>
    cases pattern with
    | nil =>
      cases text with
      | nil => simp [dispatch, lcp, tied_eq]
      | cons y s =>
        by_cases h : b = y
        · simp [dispatch, lcp, h, reports, strip]
        · simp [dispatch, lcp, h, tied_eq]
    | cons x p =>
      cases text with
      | nil =>
        by_cases h : b = x
        · subst x
          rw [reports]
          simp [dispatch, lcp, copies, strip, reports_cons_same, Nat.add_comm 1]
        · simp [dispatch, lcp, h, tied_eq]
      | cons y s =>
        by_cases hp : b = x
        · subst x
          by_cases hs : b = y
          · subst y
            rw [dispatch_cons_same, reports_cons_same, ih]
          · rw [reports]
            simp [dispatch, lcp, hs, copies, strip, reports_cons_same, Nat.add_comm 1, Nat.add_assoc]
        · by_cases hs : b = y
          · subst y
            rw [reports]
            simp [dispatch, lcp, hp, Ne.symm hp, patterns, strip, reports_cons_same, Nat.add_comm 1, Nat.add_assoc]
          · simp [dispatch, lcp, hp, hs, tied_eq]
namespace Hamming

open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.HammingDispatch
open DynApproxIdx.Main PMEdits.Main HammingSumset729.Approximation

private theorem cons_same (k a : ℕ) (p s : Word) :
    hits k (a::p) (a::s) = hits k p s := by
  cases k <;> simp [hits]

private theorem tied_eq (k : ℕ) (p s : Word) : tiedHits k p s = hits (k+1) p s := by
  cases p <;> cases s <;> rw [hits] <;> rfl

private theorem corrected_cons_same (a : ℕ) (r s : Word) :
    corrected (a::r) (a::s) = (corrected r s).map (List.cons a) := by
  simp [corrected, lcp, Nat.add_comm 1]
  cases r.drop (lcp r s) <;> cases s.drop (lcp r s) <;> rfl

private theorem route_correct (k : ℕ) (r p s : Word) :
    route k r p s = hits (k+1) p s := by
  induction r generalizing p s with
  | nil => simp [route, lcp, tied_eq]
  | cons b r ih =>
    cases p with
    | nil =>
      cases s with
      | nil => simp [route, lcp, tied_eq]
      | cons y s =>
        by_cases h : b = y
        · simp [route, lcp, h, hits, Nat.add_comm 1]
        · simp [route, lcp, h, tied_eq]
    | cons x p =>
      cases s with
      | nil =>
        by_cases h : b = x
        · subst x
          simp [route, lcp, corrected, hits, Nat.add_comm 1]
        · simp [route, lcp, h, tied_eq]
      | cons y s =>
        by_cases hp : b = x
        · subst x
          by_cases hs : b = y
          · subst y
            rw [cons_same, ← ih]
            simp [route, corrected_cons_same, lcp, Nat.add_comm 1, Function.comp_def, cons_same]
          · rw [hits, if_neg hs]
            simp [route, lcp, hs, corrected, cons_same, Nat.add_comm 1]
        · by_cases hs : b = y
          · subst y
            rw [hits, if_neg (Ne.symm hp)]
            simp [route, lcp, hp, corrected, cons_same, Nat.add_comm 1]
          · simp [route, lcp, hp, hs, tied_eq]

private theorem hits_spec (k : ℕ) (p s : Word) :
    (0 < hits k p s ↔ 0 ∈ OccH k p s) ∧ hits k p s ≤ 1 := by
  simp only [OccH, Set.mem_ofPred_eq, Nat.zero_add, frag, List.drop_zero, Nat.sub_zero]
  induction p generalizing k s with
  | nil => simp [hits, distance]
  | cons x p ih =>
    cases s with
    | nil => simp [hits]
    | cons y s =>
      by_cases h : x = y
      · subst y
        simpa [cons_same, distance] using ih k s
      · cases k with
        | zero => simp [hits, h, distance]
        | succ k => simpa [hits, h, distance] using ih k s

theorem hamming_result (k : ℕ) (reference pattern text : Word) :
    route k reference pattern text = hits (k+1) pattern text ∧
    (0 < route k reference pattern text ↔ 0 ∈ OccH (k+1) pattern text) ∧
    route k reference pattern text ≤ 1 := by
  rw [route_correct]
  exact ⟨rfl, hits_spec _ _ _⟩

end Hamming
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles PairedResources GreedyPrefix

theorem branches_spec (greedy : GreedyLaw) (edit : Bool) (k : ℕ) (r p s : Word) :
    (0 < branches edit r p s k ↔ prefixMatches edit k p s) ∧
    branches edit r p s k ≤ duplicates edit k := by
  cases edit with
  | false =>
    cases k with
    | zero => exact Hamming.hits_spec 0 p s
    | succ k => exact (Hamming.hamming_result k r p s).2
  | true =>
    have eq : branches true r p s k = reports k p s := by
      cases k with
      | zero => rfl
      | succ k => exact errata_greedy_divergence_dispatch k r p s
    rw [eq]
    refine ⟨?_, (greedy k p s).2.1⟩
    simpa [prefixMatches, PMEdits.Main.Occ, PMEdits.Main.frag] using (greedy k p s).1

private theorem missing (f : ℕ → ℕ) (id : ℕ) (db : Dictionary)
    (h : id ∉ db.map Prod.fst) : countRows f id db = 0 := by
  induction db with
  | nil => rfl
  | cons a db ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hz := ih h.2
    simp [countRows] at hz
    simp [countRows, Ne.symm h.1, hz]

private theorem countRows_spec (f : ℕ → ℕ) (id limit : ℕ) (db : Dictionary)
    (h : (db.map Prod.fst).Nodup) (hb : ∀ i, f i ≤ limit) :
    (0 < countRows f id db ↔ ∃ i, (id,i) ∈ db ∧ 0 < f i) ∧ countRows f id db ≤ limit := by
  induction db with
  | nil => simp [countRows]
  | cons a db ih =>
    obtain ⟨j,i⟩ := a
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : j = id
    · subst j
      have hz := missing f id db h.1
      have hn : ∀ t, (id,t) ∉ db := fun t ht => h.1 (List.mem_map_of_mem ht)
      simp [countRows] at hz
      simp [countRows, hz, hn, hb]
    · simpa [countRows, Ne.symm he, he] using ih h.2

theorem answer_of_counts (greedy : GreedyLaw) (edit : Bool) (k : ℕ) (r p : Word)
    (corpus : Corpus) (db : Dictionary) (labels : List ℕ) (ranges : List Interval)
    (unique : (db.map Prod.fst).Nodup)
    (valid : ∀ q ∈ ranges, q.1 ≤ q.2 ∧ q.2 < labels.length)
    (counts : ∀ id, (selected ranges (terminalRanks labels id)).length =
      countRows (fun i => branches edit r p (wordAt corpus i) k) id db) :
    Answer edit k p corpus db labels ranges := by
  have hc := fun id => countRows_spec (fun i => branches edit r p (wordAt corpus i) k)
    id (duplicates edit k) db unique (fun i => (branches_spec greedy edit k r p _).2)
  refine ⟨valid, ?_, fun id => (counts id).trans_le (hc id).2⟩
  intro id
  unfold sideHit
  have pos : ∀ xs : List ℕ, (∃ x, x ∈ xs) ↔ 0 < xs.length := by
    intro xs
    cases xs <;> simp
  rw [pos, counts, (hc id).1]
  simp only [branches_spec greedy]

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence ErrataBuckets GreedyPrefix PairedStaticRectangles

private theorem perm_tally {a b : List Entry} (h : a.Perm b) (id : ℕ) (f : Word → ℕ) :
    tally id f a = tally id f b := by
  unfold tally
  exact (h.map _).sum_eq

private theorem combine (edit : Bool) (k : ℕ) (r p : Word) (id : ℕ) (xs : List Entry) :
    tally id (beforeQuery edit k r p) (xs.filter fun e => decide (lcp r e.2 < lcp r p)) +
    tally id (atQuery edit k r p) (xs.filter fun e => decide (lcp r e.2 = lcp r p)) +
    tally id (afterQuery edit k r p) (xs.filter fun e => decide (lcp r p < lcp r e.2)) =
    tally id (fun s => branches edit r p s (k+1)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,s⟩ := a
    have single : (if lcp r s < lcp r p then beforeQuery edit k r p s else
        if lcp r s = lcp r p then atQuery edit k r p s else afterQuery edit k r p s) =
        branches edit r p s (k+1) := by
      rcases lt_trichotomy (lcp r s) (lcp r p) with h|h|h
      · cases edit <;> simp [branches, beforeQuery, dispatch, HammingDispatch.route, h]
      · cases edit <;> simp [branches, atQuery, dispatch, HammingDispatch.route, h]
      · cases edit <;> simp [branches, afterQuery, dispatch, HammingDispatch.route, h,
          Nat.not_lt_of_ge h.le, Ne.symm (Nat.ne_of_lt h)]
    simp only [tally] at ih
    rcases lt_trichotomy (lcp r s) (lcp r p) with h|h|h
    · simp [tally, h, Nat.not_lt_of_ge h.le, Nat.ne_of_lt h] at single ⊢
      rw [single]
      omega
    · simp [tally, h] at single ⊢
      rw [single]
      omega
    · simp [tally, h, Nat.not_lt_of_ge h.le, Ne.symm (Nat.ne_of_lt h)] at single ⊢
      rw [single]
      omega

theorem layer_count (buckets : BucketLaw) (edit : Bool) (k : ℕ) (r p : Word)
    (corpus : Corpus) (db : Dictionary) (id : ℕ) :
    layer edit k r p (catalog r corpus db) id =
      countRows (fun i => branches edit r p (wordAt corpus i) (k+1)) id db := by
  obtain ⟨hl,he,hu,_⟩ := buckets (fun e => lcp r e.2) (entries corpus db) (lcp r p)
  unfold layer catalog
  dsimp only
  rw [perm_tally hl, perm_tally he, perm_tally hu, combine]
  simp [tally, entries, countRows, Function.comp_def]

theorem answer_of_layer (buckets : BucketLaw) (greedy : GreedyLaw)
    (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary)
    (labels : List ℕ) (ranges : List Interval) (unique : (db.map Prod.fst).Nodup)
    (valid : ∀ q ∈ ranges, q.1 ≤ q.2 ∧ q.2 < labels.length)
    (realized : ∀ id, (selected ranges (terminalRanks labels id)).length =
      layer edit k r p (catalog r corpus db) id) :
    Answer edit (k+1) p corpus db labels ranges ∧
    let g := ErrataBuckets.splitAt (catalog r corpus db) (lcp r p)
    g.steps ≤ Nat.log 2 db.length + 1 ∧ g.lower.length + g.upper.length ≤ 2*g.steps := by
  refine ⟨answer_of_counts greedy edit (k+1) r p corpus db labels ranges unique valid
    (fun id => (realized id).trans (layer_count buckets edit k r p corpus db id)), ?_⟩
  simpa only [catalog, entries, List.length_map] using
    (buckets (fun e => lcp r e.2) (entries corpus db) (lcp r p)).2.2.2

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles
theorem realizes_of_layer (buckets : BucketLaw) (greedy : GreedyLaw)
    (P : OracleProgram) (c A : ℝ) (e d : ℕ) (build : LayerProgram P c A e d) :
    Realizes P c A e d := by
  obtain ⟨hc,hA,hd,b⟩ := build
  refine ⟨hc,hA,hd,?_⟩
  intro N alphabet k edit corpus db hN hk hv w hw
  obtain ⟨t,ht,htime,hspace,hout,hlabels,hranks,r,q⟩ :=
    b N alphabet k edit corpus db hN hk hv w hw
  refine ⟨t,ht,htime,hspace,hout,hlabels,hranks,?_⟩
  intro h hh x pc inp mem
  obtain ⟨u,ranges,hu,hcost,hcount,hcells,hpc,ho,hm,endpoints,observed⟩ :=
    q h hh x pc inp mem
  refine ⟨u,ranges,hu,hcost,hcount,hcells,hpc,ho,hm,?_⟩
  have unique := hv.2.2.2.2.1
  cases k with
  | zero =>
    exact answer_of_counts greedy edit 0 r _ corpus db _ _ unique endpoints observed
  | succ k =>
    exact (answer_of_layer buckets greedy edit k r _ corpus db _ _ unique endpoints observed).1

end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting

private theorem tally_append (id : ℕ) (f : Word → ℕ) (a b : List Entry) :
    tally id f (a ++ b) = tally id f a + tally id f b := by simp [tally]

private theorem lower_eq (edit : Bool) (k id : ℕ) (r p : Word) (xs : List Entry) :
    tally id (score edit k p) (expand edit r xs) = tally id (beforeQuery edit k r p) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show expand edit r (x::xs) =
      ((dc edit r x.2).map fun t => (x.1,t)) ++ expand edit r xs from rfl,
      tally_append,ih]
    by_cases h : x.1 = id
    · cases edit <;> simp [h,tally,score,dc,beforeQuery,Function.comp_def]
    · simp [h,tally,Function.comp_def]

private theorem upper_eq (edit : Bool) (k id : ℕ) (r p : Word) (xs : List Entry)
    (h : lcp r p ≠ p.length) :
    ((pc edit r p).map (fun v => tally id (score edit k v) xs)).sum =
      tally id (afterQuery edit k r p) xs := by
  have aux (vs : List Word) :
      (vs.map (fun v => tally id (score edit k v) xs)).sum =
        tally id (fun s => (vs.map (fun v => score edit k v s)).sum) xs := by
    induction vs with
    | nil => simp [tally]
    | cons v vs ih =>
      rw [List.map_cons,List.sum_cons,ih]
      clear ih
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
        split <;> omega
  rw [aux]
  congr 1
  funext s
  cases edit <;> simp [pc,score,afterQuery,h]

private theorem pieces (f : List Entry → ℕ) (id : ℕ) (value : Word → ℕ) (bs : List Bucket)
    (ps : List Piece) (eq : ∀ xs, f xs = tally id value xs) :
    (ps.map fun t => f (grouped bs (members t))).sum =
      tally id value (ps.flatMap fun t => grouped bs (members t)) := by
  induction ps with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons,List.sum_cons,eq,ih,List.flatMap_cons,tally_append]

private theorem sum_groups {α : Type} (f : α → List ℕ) (xs : List α) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem grouped_layer (edit : Bool) (k id : ℕ) (r p : Word) (bs : List Bucket) :
    let g := ErrataBuckets.splitAt bs (lcp r p)
    direct edit k id r p bs g +
      ((children edit r p bs g).map (fun z => tally id (score edit k z.1) z.2)).sum =
      layer edit k r p bs id := by
  let g := ErrataBuckets.splitAt bs (lcp r p)
  have lo := pieces (fun xs => tally id (score edit k p) (expand edit r xs)) id
    (beforeQuery edit k r p) bs g.lower (lower_eq edit k id r p)
  by_cases he : lcp r p = p.length
  · unfold layer children direct
    simp only [if_pos he,List.append_nil,List.map_map,Function.comp_def]
    rw [lo]
    have h : afterQuery edit k r p = fun _ => 1 := by funext s; simp [afterQuery,he]
    rw [h]
    simp only [g, Nat.add_zero]
    ac_rfl
  · have hi := pieces (fun xs => ((pc edit r p).map (fun v => tally id (score edit k v) xs)).sum)
      id (afterQuery edit k r p) bs g.upper (fun xs => upper_eq edit k id r p xs he)
    unfold layer children direct
    simp only [if_neg he,List.map_append,List.sum_append,List.map_flatMap,sum_groups,
      List.map_map,Function.comp_def]
    rw [lo,hi]
    simp only [g, Nat.add_zero]
    ac_rfl

theorem branches_score (edit : Bool) (k : ℕ) (r p s : Word) :
    branches edit r p s k = score edit k p s := by
  cases k with
  | zero => rfl
  | succ k =>
    cases edit with
    | false => exact (Hamming.hamming_result k r p s).1
    | true => exact errata_greedy_divergence_dispatch k r p s

theorem grouped_exact (buckets : BucketLaw) (edit : Bool) (k id : ℕ)
    (r p : Word) (xs : List Entry) :
    layer edit k r p (bins (fun x => lcp r x.2) xs) id =
    tally id (score edit (k+1) p) xs := by
  obtain ⟨hl,he,hu,_⟩ := buckets (fun e => lcp r e.2) xs (lcp r p)
  unfold layer
  dsimp only
  rw [perm_tally hl,perm_tally he,perm_tally hu,combine]
  simp only [branches_score]

theorem search_exact (buckets : BucketLaw) (edit : Bool) (k id : ℕ) (p : Word)
    (xs : List Entry) :
    search edit id k p xs = tally id (score edit k p) xs := by
  induction k generalizing p xs with
  | zero => rfl
  | succ k ih =>
    rw [search]
    simp only [ih]
    rw [grouped_layer,grouped_exact buckets]

theorem search_oracle (buckets : BucketLaw) (edit : Bool) (k id : ℕ)
    (r p : Word) (corpus : Corpus) (db : Dictionary) :
    search edit id (k+1) p (entries corpus db) =
      layer edit k r p (catalog r corpus db) id := by
  rw [search_exact buckets]
  exact (grouped_exact buckets edit k id r p _).symm

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting

theorem fanout (edit : Bool) (r p : Word) (bs : List Bucket) (g : Route) :
    (children edit r p bs g).length ≤ (if edit then 3 else 1)*(g.lower.length+g.upper.length) := by
  have hp : (pc edit r p).length ≤ (if edit then 3 else 1) := by
    cases edit <;> simp only [pc,patterns,HammingDispatch.corrected] <;>
      cases r.drop (lcp r p) <;> cases p.drop (lcp r p) <;> simp
  have aux (ps : List Piece) :
      (ps.flatMap fun t => (pc edit r p).map fun v => (v,grouped bs (members t))).length ≤
        (if edit then 3 else 1)*ps.length := by
    induction ps with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
      omega
  have h := aux g.upper
  unfold children
  rw [List.length_append,List.length_map]
  split
  · simp only [List.length_nil];split <;> omega
  · split at h <;> split <;> omega

theorem local_cost (buckets : BucketLaw) (edit : Bool) (r p : Word) (xs : List Entry) :
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    g.steps + (children edit r p bs g).length ≤
      (if edit then 7 else 3)*(Nat.log 2 xs.length+1) := by
  obtain ⟨_,_,_,a,b⟩ := buckets (fun x => lcp r x.2) xs (lcp r p)
  let bs := bins (fun x => lcp r x.2) xs
  have h := fanout edit r p bs (ErrataBuckets.splitAt bs (lcp r p))
  dsimp only [bs] at *
  split at h <;> split <;> omega

theorem per_label (buckets : BucketLaw) (greedy : GreedyLaw) (edit : Bool) (k id : ℕ)
    (p : Word) (corpus : Corpus) (db : Dictionary) (hu : (db.map Prod.fst).Nodup) :
    (0 < search edit id k p (entries corpus db) ↔
      ∃ i, (id,i) ∈ db ∧ prefixMatches edit k p (wordAt corpus i)) ∧
    search edit id k p (entries corpus db) ≤ PairedResources.duplicates edit k := by
  have h := countRows_spec (fun i => branches edit [] p (wordAt corpus i) k) id
    (PairedResources.duplicates edit k) db hu (fun i => (branches_spec greedy edit k [] p _).2)
  simp only [branches_spec greedy] at h
  rw [search_exact buckets]
  simpa only [countRows,tally,entries,List.map_map,Function.comp_def,branches_score] using h
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GroupRouting

private theorem block_le (ps : List Piece) (bs : List Bucket) (t : Piece) (ht : t ∈ ps) :
    (grouped bs (members t)).length ≤ (ps.flatMap fun v => grouped bs (members v)).length := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp ht with rfl|h
    · omega
    · have := ih h
      omega

private theorem expand_bound (edit : Bool) (r : Word) (xs : List Entry) :
    (expand edit r xs).length ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    have n : (dc edit r x.2).length ≤ 3 := by
      cases edit <;> simp only [dc,copies,HammingDispatch.corrected] <;>
        cases r.drop (lcp r x.2) <;> cases x.2.drop (lcp r x.2) <;> simp
    simp only [expand,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    omega

theorem child_size (buckets : BucketLaw) (edit : Bool) (r p : Word) (xs : List Entry) :
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    ∀ z ∈ children edit r p bs g, z.2.length ≤ 3 * xs.length := by
  obtain ⟨lo,_,hi,_⟩ := buckets (fun x => lcp r x.2) xs (lcp r p)
  let bs := bins (fun x => lcp r x.2) xs
  let g := ErrataBuckets.splitAt bs (lcp r p)
  intro _ _ z hz
  unfold children at hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have e := (block_le g.lower bs t ht).trans (lo.length_eq.trans_le (List.length_filter_le _ _))
    exact (expand_bound edit r _).trans (Nat.mul_le_mul_left 3 e)
  · change z ∈ (if lcp r p = p.length then [] else g.upper.flatMap
      fun t => (pc edit r p).map fun v => (v,grouped bs (members t))) at h
    split at h
    · contradiction
    · obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have e := (block_le g.upper bs t ht).trans (hi.length_eq.trans_le (List.length_filter_le _ _))
      exact e.trans (by omega)

private theorem sum_le (zs : List State) (f : State → ℕ) (B : ℕ) (h : ∀ z ∈ zs, f z ≤ B) :
    (zs.map f).sum ≤ zs.length * B := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have a := h z (by simp)
    have b := ih (fun x hx => h x (by simp [hx]))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem routeWork_le (buckets : BucketLaw) (edit : Bool) (k : ℕ) (p : Word)
    (xs : List Entry) (N : ℕ) (enough : 3^k * xs.length ≤ N) :
    routeWork edit k p xs ≤ ((if edit then 7 else 3)*(Nat.log 2 N+1))^k := by
  let C := (if edit then 7 else 3)*(Nat.log 2 N+1)
  have cp : 0 < C := Nat.mul_pos (by split <;> decide) (Nat.succ_pos _)
  induction k generalizing xs p with
  | zero => simp [routeWork]
  | succ k ih =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    let zs := children edit r p bs g
    have size : xs.length ≤ N :=
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 3))).trans enough
    have loc : g.steps + zs.length ≤ C := (local_cost buckets edit r p xs).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right size)))
    have h : ∀ z ∈ zs, routeWork edit k z.1 z.2 ≤ C^k := by
      intro z hz
      apply ih
      have hs := child_size buckets edit r p xs z hz
      apply (Nat.mul_le_mul_left _ hs).trans
      rwa [← Nat.mul_assoc, ← Nat.pow_succ]
    rw [routeWork]
    apply (Nat.add_le_add_left (sum_le zs (fun z => routeWork edit k z.1 z.2) _ h) g.steps).trans
    calc
      _ ≤ g.steps * C^k + zs.length * C^k :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos cp)) _
      _ = (g.steps + zs.length)*C^k := (Nat.add_mul _ _ _).symm
      _ ≤ C*C^k := Nat.mul_le_mul_right _ loc
      _ = C^(k+1) := by rw [Nat.pow_succ, Nat.mul_comm]
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles

theorem layer_of_search (buckets : BucketLaw) (edit : Bool) (k : ℕ) (r p : Word)
    (corpus : Corpus) (db : Dictionary) (labels : List ℕ) (ranges : List Interval)
    (valid : ∀ q ∈ ranges, q.1 ≤ q.2 ∧ q.2 < labels.length)
    (realized : ∀ id, (selected ranges (terminalRanks labels id)).length =
      search edit id k p (entries corpus db)) :
    LayerOutput edit k r p corpus db labels ranges := by
  refine ⟨valid,fun id => ?_⟩
  rw [realized id]
  cases k with
  | zero =>
    simp only [search,entries,tally,branches,countRows,score,List.map_map,Function.comp_def]
  | succ k => exact search_oracle buckets edit k id r p corpus db
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

private theorem split_spec (xs : List Item) (q : ℕ) (h : q < mass xs) :
    ∃ a t b, split xs q = (a,some t,b) ∧ xs = a ++ [t] ++ b ∧
      mass a ≤ q ∧ mass b + q < mass xs := by
  induction xs generalizing q with
  | nil => simp [mass] at h
  | cons i xs ih =>
    have m : ∀ x : Item, ∀ ys : List Item, mass (x::ys) = x.2 + mass ys :=
      fun x ys => by simp [mass]
    rw [m] at h ⊢
    by_cases hi : q < i.2
    · exact ⟨[],i,xs, by simp [split,hi], rfl, Nat.zero_le _, by omega⟩
    · obtain ⟨a,t,b,e,r,ha,hb⟩ := ih (q-i.2) (by omega)
      exact ⟨i::a,t,b,by simp [split,hi,e],by rw [r];rfl,by rw [m];omega,by omega⟩

theorem build_exact (f : ℕ) (xs : List Item) (hp : ∀ x ∈ xs, 0 < x.2)
    (h : mass xs < 2^f) (q : ℕ) :
    contents (build f xs) = xs ∧ (route q (build f xs)).steps ≤ f := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons i xs =>
      have := hp i (by simp)
      simp [mass] at h
      omega
  | succ f ih =>
    by_cases he : xs = []
    · subst xs; simp [build,split,contents,route]
    have hm : 0 < mass xs := by
      cases xs with
      | nil => contradiction
      | cons i xs =>
        have := hp i (by simp)
        simp [mass]
        omega
    obtain ⟨a,t,b,e,r,ha,hb⟩ := split_spec xs (mass xs/2) (by omega)
    rw [Nat.pow_succ] at h
    obtain ⟨ea,sa⟩ := ih a (fun x hx => hp x (by rw [r];simp [hx])) (by omega)
    obtain ⟨eb,sb⟩ := ih b (fun x hx => hp x (by rw [r];simp [hx])) (by omega)
    simp only [build,e,contents,ea,eb]
    refine ⟨r.symm,?_⟩
    rw [route]
    split
    · exact Nat.succ_le_succ sa
    · split
      · exact Nat.succ_le_succ sb
      · exact Nat.succ_le_succ (Nat.zero_le _)

theorem pieces_bound (q : ℕ) (t : Tree) :
    (route q t).lower.length + (route q t).upper.length ≤ 2*(route q t).steps := by
  induction t with
  | empty => simp [route]
  | node a t b ih jh =>
    simp only [route]
    split
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · split
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · exact le_rfl
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

theorem route_correct (q : ℕ) (tree : Tree)
    (hs : (contents tree).Pairwise (fun a b => a.1 < b.1)) :
    let g := route q tree
    payload g.lower ++ g.equal.toList ++ payload g.upper = contents tree ∧
    (∀ i ∈ payload g.lower, i.1 < q) ∧
    (∀ i ∈ g.equal.toList, i.1 = q) ∧
    (∀ i ∈ payload g.upper, q < i.1) := by
  induction tree with
  | empty => simp [route,payload,contents]
  | node a t b ih jh =>
    simp only [contents,List.append_assoc,List.singleton_append,List.pairwise_append,
      List.pairwise_cons] at hs
    have ha : ∀ i ∈ contents a, i.1 < t.1 := fun i hi => hs.2.2 i hi t (by simp)
    have hb := hs.2.1.1
    obtain ⟨ea,la,ma,ua⟩ := ih hs.1
    obtain ⟨eb,lb,mb,ub⟩ := jh hs.2.1.2
    simp only [route,contents]
    split
    next h =>
      refine ⟨?_,la,ma,?_⟩
      · simp [payload, members, List.append_assoc] at ea ⊢
        rw [← ea]; simp
      · intro i hi
        simp [payload,members] at hi
        rcases hi with hi|rfl|hi
        · exact ua i (by simpa [payload,members] using hi)
        · exact h
        · exact Nat.lt_trans h (hb i hi)
    next h =>
      split
      next j =>
        refine ⟨?_,?_,mb,ub⟩
        · simp [payload,members,List.append_assoc] at eb ⊢
          rw [← eb]
        · intro i hi
          simp [payload,members] at hi
          rcases hi with hi|rfl|hi
          · exact Nat.lt_trans (ha i hi) j
          · exact j
          · exact lb i (by simpa [payload,members] using hi)
      next j =>
        have eq := Nat.le_antisymm (Nat.le_of_not_gt h) (Nat.le_of_not_gt j)
        subst q
        simp [payload,members]
        exact ⟨fun x y => ha (x,y),fun x y => hb (x,y)⟩
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.ErrataBuckets
open WeightedGroups GroupRouting

theorem gather_spec (tag : Entry → ℕ) (xs : List Entry)
    (hs : xs.Pairwise (fun x y => tag x ≤ tag y)) :
    (gather tag xs).flatMap Prod.snd = xs ∧ good tag (gather tag xs) := by
  induction xs with
  | nil => simp [gather,good]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
    obtain ⟨e,hg⟩ := ih hxs
    rw [gather]
    cases hh : gather tag xs with
    | nil =>
      rw [hh] at e
      subst xs
      simp [good]
      exact fun _ _ h => congrArg tag h
    | cons b bs =>
      obtain ⟨j,ys⟩ := b
      rw [hh] at e hg
      obtain ⟨hp,hy⟩ := hg
      obtain ⟨ne,ty⟩ := hy (j,ys) (by simp)
      have le : tag x ≤ j := by
        cases ys with
        | nil => contradiction
        | cons y ys =>
          have := hx y (by rw [← e];simp)
          exact this.trans_eq (ty y (by simp))
      obtain ⟨hj,ht⟩ := List.pairwise_cons.mp hp
      by_cases eq : tag x = j
      · simp only [if_pos eq]
        refine ⟨by rw [← e];simp, List.pairwise_cons.mpr ⟨hj,ht⟩,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · refine ⟨by simp,?_⟩
          intro y h
          rcases List.mem_cons.mp h with rfl|h
          · exact eq
          · exact ty _ h
        · exact hy b (by simp [hb])
      · simp only [if_neg eq]
        refine ⟨by rw [← e];simp,List.pairwise_cons.mpr ⟨?_,hp⟩,?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact Nat.lt_of_le_of_ne le eq
          · exact Nat.lt_of_le_of_lt le (hj b hb)
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · simp
          · exact hy b hb

theorem lookup_good {bs : List Bucket} (hp : bs.Pairwise (fun a b => a.1 < b.1))
    (b : Bucket) (hb : b ∈ bs) : contentsOf bs b.1 = b.2 := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    obtain ⟨j,ys⟩ := a
    obtain ⟨hj,ht⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hb with rfl|hb
    · simp [contentsOf]
    · have h : b.1 ≠ j := Ne.symm (Nat.ne_of_lt (hj b hb))
      simpa [contentsOf,List.lookup_cons,beq_eq_false_iff_ne.mpr h] using ih ht hb

theorem all_groups {bs : List Bucket} (hp : bs.Pairwise (fun a b => a.1 < b.1)) :
    grouped bs (weights bs) = bs.flatMap Prod.snd := by
  simp only [grouped,weights,List.flatMap_map]
  have aux (ys : List Bucket) (h : ∀ b ∈ ys, b ∈ bs) :
      (ys.flatMap fun b => contentsOf bs b.1) = ys.flatMap Prod.snd := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      rw [List.flatMap_cons,List.flatMap_cons,lookup_good hp b (h b (by simp)),
        ih (fun x hx => h x (by simp [hx]))]
  exact aux bs (fun _ h => h)

theorem mass_weights (bs : List Bucket) : mass (weights bs) = (bs.flatMap Prod.snd).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [mass,weights] at ih ⊢
    exact ih

theorem group_tag {tag : Entry → ℕ} {bs : List Bucket} (hg : good tag bs)
    {is : List Item} (hi : ∀ i ∈ is, i ∈ weights bs) {p : ℕ → Prop}
    (h : ∀ i ∈ is, p i.1) : ∀ x ∈ grouped bs is, p (tag x) := by
  intro x hx
  obtain ⟨i,hei,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hi i hei)
  change x ∈ contentsOf bs b.1 at hx
  rw [lookup_good hg.1 b hb] at hx
  rw [(hg.2 b hb).2 x hx]
  exact h _ hei

theorem three {xs l m u : List Entry} (tag : Entry → ℕ) (q : ℕ)
    (h : (l ++ m ++ u).Perm xs)
    (hl : ∀ x ∈ l, tag x < q) (hm : ∀ x ∈ m, tag x = q) (hu : ∀ x ∈ u, q < tag x) :
    l.Perm (xs.filter fun x => decide (tag x < q)) ∧
    m.Perm (xs.filter fun x => decide (tag x = q)) ∧
    u.Perm (xs.filter fun x => decide (q < tag x)) := by
  have full (ys : List Entry) (p : Entry → Prop) [DecidablePred p] (a : ∀ x ∈ ys, p x) :
      (ys.filter fun x => decide (p x)) = ys :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (a x hx))
  have none (ys : List Entry) (p : Entry → Prop) [DecidablePred p] (a : ∀ x ∈ ys, ¬ p x) :
      (ys.filter fun x => decide (p x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx e => a x hx (of_decide_eq_true e))
  refine ⟨?_,?_,?_⟩
  · have a := h.filter (fun x => decide (tag x < q))
    rw [List.filter_append,List.filter_append,full l _ hl,
      none m (fun x => tag x < q) (fun x hx => by rw [hm x hx];exact Nat.lt_irrefl _),
      none u (fun x => tag x < q) (fun x hx => Nat.not_lt_of_ge (hu x hx).le)] at a
    simpa using a
  · have a := h.filter (fun x => decide (tag x = q))
    rw [List.filter_append,List.filter_append,full m _ hm,
      none l (fun x => tag x = q) (fun x hx => Nat.ne_of_lt (hl x hx)),
      none u (fun x => tag x = q) (fun x hx => Ne.symm (Nat.ne_of_lt (hu x hx)))] at a
    simpa using a
  · have a := h.filter (fun x => decide (q < tag x))
    rw [List.filter_append,List.filter_append,full u _ hu,
      none m (fun x => q < tag x) (fun x hx => by rw [hm x hx];exact Nat.lt_irrefl _),
      none l (fun x => q < tag x) (fun x hx => Nat.not_lt_of_ge (hl x hx).le)] at a
    simpa using a
end DynApproxIdx.Main.ErrataBuckets

namespace DynApproxIdx.Main.StaticRank
open WeightedGroups GroupRouting ErrataBuckets PairedStaticRectangles StaticErrataOracleIndex

private theorem size_group {bs : List Bucket} (hp : bs.Pairwise (fun a b => a.1 < b.1))
    (xs : List Item) (inside : ∀ i ∈ xs, i ∈ weights bs) :
    (grouped bs xs).length = mass xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := ih (fun j hj => inside j (by simp [hj]))
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (inside i (by simp))
    simp only [grouped,mass,List.flatMap_cons,List.length_append,List.map_cons,
      List.sum_cons,lookup_good hp b hb] at h ⊢
    rw [h]

end DynApproxIdx.Main.StaticRank
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

theorem budget_mono {d e : ℕ} (h : d ≤ e) (k : ℕ) : budget d k ≤ budget e k :=
  Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega))

theorem budget_step (d k : ℕ) :
    budget (d+1) (k+1) = 7 * budget (d+3) k + budget d (k+1) := by
  unfold budget
  rw [show d+1+3*(k+1) = (d+3*(k+1)).succ by omega, Nat.choose_succ_succ,
    Nat.mul_add, show d+3+3*k = d+3*(k+1) by omega, Nat.pow_succ, Nat.mul_comm (7^k) 7,
    Nat.mul_assoc]

theorem weighted_charge (lo hi : Piece → ℕ) (q k : ℕ) (all : List Item)
    (price : ∀ (p : Piece) (d : ℕ), (∀ i ∈ members p, i ∈ all) →
      mass (members p) < 2^(d+1) →
      lo p ≤ 3 * budget (d+3) k ∧ hi p ≤ 3 * budget (d+3) k)
    (f : ℕ) (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2)
    (inside : ∀ i ∈ xs, i ∈ all) (h : mass xs < 2^f) :
    charges lo hi (route q (build f xs)) ≤ budget f (k+1) := by
  induction f generalizing xs with
  | zero => simp [build,route,charges]
  | succ f ih =>
    by_cases he : xs = []
    · subst xs; simp [build,split,route,charges]
    have hm : 0 < mass xs := by
      cases xs with
      | nil => contradiction
      | cons i xs =>
        have := hp i (by simp)
        simp [mass]
        omega
    obtain ⟨a,t,b,e,r,ha,hb⟩ := split_spec xs (mass xs/2) (by omega)
    have pa : ∀ i ∈ a, 0 < i.2 := fun i hi => hp i (by rw [r];simp [hi])
    have pb : ∀ i ∈ b, 0 < i.2 := fun i hi => hp i (by rw [r];simp [hi])
    have ia : ∀ i ∈ a, i ∈ all := fun i hi => inside i (by rw [r];simp [hi])
    have ib : ∀ i ∈ b, i ∈ all := fun i hi => inside i (by rw [r];simp [hi])
    have hu : mass a < 2^f ∧ mass b < 2^f := by rw [Nat.pow_succ] at h; omega
    have ea := (build_exact f a pa hu.1 q).1
    have eb := (build_exact f b pb hu.2 q).1
    have ea' : members (.sub (build f a)) = a := ea
    have eb' : members (.sub (build f b)) = b := eb
    have ax := price (.sub (build f a)) f (by rw [ea'];exact ia) (by rw [ea'];omega)
    have bx := price (.sub (build f b)) f (by rw [eb'];exact ib) (by rw [eb'];omega)
    have tx := price (.one t) f (by intro i hi; simp [members] at hi; subst i; apply inside;rw [r];simp)
      (by rw [r] at h; simp [members,mass] at h ⊢;omega)
    have ca := ih a pa ia hu.1
    have cb := ih b pb ib hu.2
    have pos : 0 < budget (f+3) k :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos (by omega))
    simp only [charges] at ca cb
    simp only [build,e,route,budget_step,charges]
    split
    · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      omega
    · split
      · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
        omega
      · simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil];omega
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups GroupRouting ErrataBuckets ErrataDivergence

private theorem sum_price (vs : List Word) (f : Word → ℕ) (B : ℕ)
    (h : ∀ v, f v ≤ B) : (vs.map f).sum ≤ vs.length * B := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have := h v
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem routeWork_sharp (edit : Bool) (k : ℕ) (p : Word) (xs : List Entry) :
    routeWork edit k p xs ≤ budget (Nat.log 2 xs.length+1) k := by
  induction k generalizing p xs with
  | zero => simp [routeWork,budget]
  | succ k ih =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let tag := fun x : Entry => lcp r x.2
    let cmp := fun a b : Entry => decide (tag a ≤ tag b)
    have sort : (xs.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
      have h := List.pairwise_mergeSort (le := cmp)
        (by simp [cmp];intros;omega)
        (by simp [cmp];intros;omega) xs
      simpa only [cmp,decide_eq_true_eq] using h
    let bs := bins tag xs
    have h : bs.flatMap Prod.snd = xs.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
    have pos : ∀ i ∈ weights bs, 0 < i.2 := by
      intro i hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
      exact List.length_pos_iff.mpr (h.2.2 b hb).1
    have me : mass (weights bs) = xs.length := by
      rw [mass_weights,h.1,(List.mergeSort_perm xs cmp).length_eq]
    let lo := fun t => routeWork edit k p (expand edit r (grouped bs (members t)))
    let hi := fun t => if lcp r p = p.length then 0 else
      ((pc edit r p).map fun v => routeWork edit k v (grouped bs (members t))).sum
    have price : ∀ t d, (∀ i ∈ members t, i ∈ weights bs) → mass (members t) < 2^(d+1) →
        lo t ≤ 3 * budget (d+3) k ∧ hi t ≤ 3 * budget (d+3) k := by
      intro t d incl lim
      have size := StaticRank.size_group h.2.1 (members t) incl
      have aux (v : Word) (ys : List Entry) (hy : ys.length ≤ 3 * mass (members t)) :
          routeWork edit k v ys ≤ budget (d+3) k := by
        apply (ih v ys).trans
        apply budget_mono
        by_cases z : ys.length = 0
        · simp [z]
        have bound : ys.length < 2^(d+3) := by
          rw [show d+3 = d+1+2 by omega,Nat.pow_add];omega
        exact Nat.log_lt_of_lt_pow z bound
      constructor
      · have a := aux p _ ((expand_bound edit r _).trans (Nat.mul_le_mul_left 3 size.le))
        exact a.trans (by omega)
      · unfold hi
        split
        · exact Nat.zero_le _
        · have plen : (pc edit r p).length ≤ 3 := by
            cases edit <;> simp only [pc,patterns,HammingDispatch.corrected] <;>
              cases r.drop (lcp r p) <;> cases p.drop (lcp r p) <;> simp
          exact (sum_price (pc edit r p) (fun v => routeWork edit k v (grouped bs (members t)))
            _ (fun v => aux v _ (by omega))).trans (Nat.mul_le_mul_right _ plen)
    have cost := weighted_charge lo hi (lcp r p) k (weights bs) price _ (weights bs) pos
      (fun _ h => h) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    apply le_trans _ (cost.trans (budget_mono (by rw [me]) _))
    let g := ErrataBuckets.splitAt bs (lcp r p)
    change g.steps + ((children edit r p bs g).map (fun z => routeWork edit k z.1 z.2)).sum ≤
      charges lo hi g
    by_cases he : lcp r p = p.length
    · simp [children,he,charges,hi,lo,Function.comp_def]
    · simp only [children,if_neg he,List.map_append,List.sum_append,List.map_flatMap,
        sum_groups,List.map_map,Function.comp_def,charges,hi,lo,Nat.add_assoc,le_refl]
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.WeightedGroups

theorem budget_F (n N k : ℕ) (hn : n ≤ N) (hn2 : 2 ≤ N) (hk : k ≤ Nat.log 2 N) :
    (budget (Nat.log 2 n + 1) k : ℝ) ≤ PairedResources.F 35 (Real.logb 2 N) k := by
  have hL : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
    simpa using Real.natLog_le_logb N 2
  have h1 : 1 ≤ Nat.log 2 N := by
    have h := Nat.log_mono_right (b := 2) hn2
    exact (show 1 ≤ Nat.log 2 2 by decide).trans h
  let a := Nat.log 2 n + 1 + 3*k
  have ha : a ≤ 5 * Nat.log 2 N := by
    have := Nat.log_mono_right (b := 2) hn
    unfold a
    omega
  have hreal : (a : ℝ) ≤ 5 * (Nat.log 2 N : ℝ) := by exact_mod_cast ha
  have hu : 7 * (a : ℝ) ≤ 35 * Real.logb 2 N := by linarith
  unfold budget PairedResources.F
  push_cast
  calc
    _ ≤ (7 : ℝ)^k * ((a : ℝ)^k / (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div k a) (by positivity)
    _ = (7 * (a : ℝ))^k / (k.factorial : ℝ) := by rw [mul_pow,mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu k) (by positivity)
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups ErrataBuckets ErrataDivergence

theorem recursive_routing_F (edit : Bool) (N k : ℕ) (p : Word) (xs : List Entry)
    (hn : xs.length ≤ N) (hN : 2 ≤ N) (hk : k ≤ Nat.log 2 N) :
    (routeWork edit k p xs : ℝ) ≤ PairedResources.F 35 (Real.logb 2 N) k := by
  apply le_trans _ (budget_F xs.length N k hn hN hk)
  exact_mod_cast routeWork_sharp edit k p xs
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticRank
open GroupRouting WeightedGroups

theorem seek_spec (q : ℕ) (tree : Tree) :
    let g := route q tree
    let w := seek q (annotate tree)
    w.start = mass (payload g.lower) ∧ w.count = mass g.equal.toList ∧ w.steps = g.steps := by
  induction tree with
  | empty => simp [route,seek,annotate,mass,payload]
  | node a t b ih jh =>
    simp only [annotate,seek,route]
    split
    · exact ⟨ih.1,ih.2.1,congrArg Nat.succ ih.2.2⟩
    · split
      · refine ⟨?_,jh.2.1,congrArg Nat.succ jh.2.2⟩
        rw [jh.1]
        simp [mass,payload,members,Nat.add_assoc]
      · simp [mass,payload,members]

theorem seek_build (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2)
    (hs : xs.Pairwise (fun a b => a.1 < b.1)) (q : ℕ) :
    let tree := build (Nat.log 2 (mass xs)+1) xs
    let w := seek q (annotate tree)
    w.steps ≤ Nat.log 2 (mass xs)+1 ∧
    ∃ l m u, xs = l ++ m ++ u ∧ w.start = mass l ∧ w.count = mass m ∧
      (∀ i ∈ l, i.1 < q) ∧ (∀ i ∈ m, i.1 = q) ∧ (∀ i ∈ u, q < i.1) := by
  let tree := build (Nat.log 2 (mass xs)+1) xs
  have ⟨he,hb⟩ := build_exact _ xs hp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) q
  have ⟨a,b,c⟩ := seek_spec q tree
  have ⟨e,l,m,u⟩ := route_correct q tree (by unfold tree;rw [he];exact hs)
  exact ⟨c.trans_le hb,_,_,_,he.symm.trans e.symm,a,b,l,m,u⟩

end DynApproxIdx.Main.StaticRank

namespace DynApproxIdx.Main.StaticRank
open PairedStaticRectangles StaticErrataOracleIndex

theorem slice (a b c : List ℕ) (id : ℕ) :
    selected (intervals a.length b.length) (terminalRanks (a ++ b ++ c) id) =
      (terminalRanks b id).map (fun j => a.length+j) := by
  by_cases hz : b.length = 0
  · simp [intervals,hz,selected,terminalRanks]
  let pred := fun j => decide (In (a.length,a.length+b.length-1) j) &&
    decide ((a ++ b ++ c)[j]? = some id)
  have hl : (List.range a.length).filter pred = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    have := List.mem_range.mp hj
    simp [pred,In,Nat.not_le_of_gt this]
  have hr : ((List.range c.length).map (fun i => a.length+b.length+i)).filter pred = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    have hn : ¬ a.length+b.length+i ≤ a.length+b.length-1 := by omega
    simp [pred,In,hn]
  simp only [intervals,if_neg hz,selected,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    select,terminalRanks,List.length_append,List.filter_filter,List.range_add,List.filter_append]
  rw [hl,hr,List.nil_append,List.append_nil,List.filter_map]
  congr 1
  apply List.filter_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  have h : In (a.length,a.length+b.length-1) (a.length+j) := by
    unfold In;dsimp;omega
  have lt : a.length+j < (a++b).length := by simp [hj']
  simp only [Function.comp_apply,decide_eq_true h,Bool.true_and,
    List.getElem?_append_left lt, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

end DynApproxIdx.Main.StaticRank

namespace DynApproxIdx.Main.StaticRank
open WeightedGroups GroupRouting ErrataBuckets PairedStaticRectangles StaticErrataOracleIndex

theorem direct_rank (tag : Entry → ℕ) (db : List Entry) (q : ℕ) :
    let bs := bins tag db
    let w := seek q (index bs)
    w.steps ≤ Nat.log 2 db.length + 1 ∧
    ∃ l m u : List Entry, (l ++ m ++ u).Perm db ∧
      m.Perm (db.filter fun x => decide (tag x = q)) ∧
      u.Perm (db.filter fun x => decide (q < tag x)) ∧
      (∀ id, selected (intervals w.start w.count) (terminalRanks (terminal bs) id) =
        (terminalRanks (m.map Prod.fst) id).map (fun j => l.length+j)) ∧
      (∀ id, selected (intervals (w.start+w.count) (db.length-(w.start+w.count)))
          (terminalRanks (terminal bs) id) =
        (terminalRanks (u.map Prod.fst) id).map (fun j => l.length+m.length+j)) := by
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp];intros;omega)
      (by simp [cmp];intros;omega) db
    simpa only [cmp,decide_eq_true_eq] using h
  let bs := bins tag db
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  have hp : (weights bs).Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_map.mpr h.2.1
  have pos : ∀ i ∈ weights bs, 0 < i.2 := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (h.2.2 b hb).1
  obtain ⟨t,l,m,u,e,a,b,hl,hm,hu⟩ := seek_build (weights bs) pos hp q
  have il : ∀ i ∈ l, i ∈ weights bs := fun i hi => by rw [e];simp [hi]
  have im : ∀ i ∈ m, i ∈ weights bs := fun i hi => by rw [e];simp [hi]
  have iu : ∀ i ∈ u, i ∈ weights bs := fun i hi => by rw [e];simp [hi]
  have eq : bs.flatMap Prod.snd = grouped bs l ++ grouped bs m ++ grouped bs u := by
    rw [← all_groups h.2.1,e]
    simp only [grouped,List.flatMap_append]
  have perm : (grouped bs l ++ grouped bs m ++ grouped bs u).Perm db := by
    rw [← eq,h.1]
    exact List.mergeSort_perm db cmp
  have part := three tag q perm (group_tag h.2 il (p := fun n => n < q) hl)
    (group_tag h.2 im (p := fun n => n = q) hm) (group_tag h.2 iu (p := fun n => q < n) hu)
  have mass_eq : mass (weights bs) = db.length := by
    rw [mass_weights,h.1,(List.mergeSort_perm db cmp).length_eq]
  refine ⟨t.trans (by rw [mass_eq]),_,_,_,perm,part.2.1,part.2.2,?_,?_⟩
  · intro id
    change selected (intervals (seek q (index bs)).start (seek q (index bs)).count)
      (terminalRanks (terminal bs) id) = _
    unfold index terminal
    rw [a,b,← size_group h.2.1 l il,← size_group h.2.1 m im,eq,List.map_append,List.map_append]
    simpa only [List.length_map] using slice ((grouped bs l).map Prod.fst)
      ((grouped bs m).map Prod.fst) ((grouped bs u).map Prod.fst) id
  · intro id
    dsimp only [index,terminal]
    rw [a,b,← size_group h.2.1 l il,← size_group h.2.1 m im,eq,List.map_append,List.map_append,
      ← perm.length_eq,List.length_append,List.length_append,Nat.add_sub_cancel_left]
    simpa only [List.length_map,List.length_append,List.append_nil] using
      slice (((grouped bs l).map Prod.fst) ++ ((grouped bs m).map Prod.fst))
        ((grouped bs u).map Prod.fst) [] id
end DynApproxIdx.Main.StaticRank

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

theorem alpha_withHead {L : List ℕ} {ys : List Entry} (h : Alpha L ys) (c : ℕ) :
    Alpha L (withHead c ys) := by
  intro e he a ha
  exact h e (List.mem_of_mem_filter he) a ha

theorem alpha_tails {L : List ℕ} {ys : List Entry} (h : Alpha L ys) (c : ℕ) :
    Alpha L (tails c ys) := by
  intro e he a ha
  obtain ⟨⟨i, w⟩, hmem, hw⟩ := List.mem_filterMap.mp he
  cases w with
  | nil => simp at hw
  | cons z zs =>
    by_cases hz : z = c
    · have hw' : (i, zs) = e := by simpa [hz] using hw
      subst hw'
      exact h (i, z::zs) hmem a (List.mem_cons_of_mem z ha)
    · exfalso
      simp [hz] at hw

theorem tally_cons (id : ℕ) (f : Word → ℕ) (e : Entry) (ys : List Entry) :
    tally id f (e::ys) = (if e.1 = id then f e.2 else 0) + tally id f ys := by
  simp [tally]

theorem tally_zero (id : ℕ) (ys : List Entry) : tally id (fun _ => 0) ys = 0 := by
  induction ys with
  | nil => rfl
  | cons e ys ih => rw [tally_cons, ih]; split <;> rfl

theorem tally_add (id : ℕ) (f g : Word → ℕ) (ys : List Entry) :
    tally id (fun w => f w + g w) ys = tally id f ys + tally id g ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    rw [tally_cons, tally_cons, tally_cons, ih]
    by_cases h : e.1 = id <;> simp [h] <;> omega

theorem tally_congr (id : ℕ) {f g : Word → ℕ} (ys : List Entry)
    (h : ∀ e ∈ ys, f e.2 = g e.2) : tally id f ys = tally id g ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    rw [tally_cons, tally_cons, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    rw [h e (by simp)]

theorem sum_tally (id : ℕ) (M : List ℕ) (F : ℕ → Word → ℕ) (ys : List Entry) :
    (M.map fun y => tally id (F y) ys).sum =
      tally id (fun w => (M.map fun y => F y w).sum) ys := by
  induction M with
  | nil => simp [tally_zero]
  | cons y M ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← tally_add]

theorem tails_nil_row (c i : ℕ) (ys : List Entry) :
    tails c ((i,[])::ys) = tails c ys := by simp [tails]

theorem tails_cons_row (c i z : ℕ) (zs : Word) (ys : List Entry) :
    tails c ((i,z::zs)::ys) = if z = c then (i,zs) :: tails c ys else tails c ys := by
  by_cases h : z = c <;> simp [tails, h]

theorem tally_tails (id c : ℕ) (f : Word → ℕ) (ys : List Entry) :
    tally id f (tails c ys) = tally id (tailFn c f) ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    obtain ⟨i, w⟩ := e
    cases w with
    | nil =>
      rw [tails_nil_row, ih, tally_cons id (tailFn c f)]
      simp [tailFn]
    | cons z zs =>
      rw [tails_cons_row, tally_cons id (tailFn c f)]
      by_cases h : z = c
      · simp [h, tally_cons, ih, tailFn]
      · simp [h, ih, tailFn]

theorem tally_withHead (id c : ℕ) (f : Word → ℕ) (ys : List Entry) :
    tally id f (withHead c ys) = tally id (headFn c f) ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    by_cases h : e.2.head? = some c
    · have hw : withHead c (e::ys) = e :: withHead c ys := by simp [withHead, h]
      rw [hw, tally_cons, tally_cons, ih]
      simp [headFn, h]
    · have hw : withHead c (e::ys) = withHead c ys := by simp [withHead, h]
      rw [hw, ih, tally_cons]
      simp [headFn, h]

theorem tally_empty (id v : ℕ) (ys : List Entry) :
    tally id (fun _ => v) (emptyRows ys) = tally id (fun w => if w.isEmpty then v else 0) ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    by_cases h : e.2.isEmpty = true
    · have hw : emptyRows (e::ys) = e :: emptyRows ys := by simp [emptyRows, h]
      rw [hw, tally_cons, tally_cons, ih]
      simp [h]
    · have hw : emptyRows (e::ys) = emptyRows ys := by simp only [emptyRows, List.filter_cons, if_neg h]
      rw [hw, ih, tally_cons]
      simp [h]

theorem tally_dropRows (id d : ℕ) (f : Word → ℕ) (ys : List Entry) :
    tally id f (ys.map fun e => (e.1, e.2.drop d)) = tally id (fun w => f (w.drop d)) ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih => rw [List.map_cons, tally_cons, tally_cons, ih]

theorem sum_ite_mem (M : List ℕ) (hM : M.Nodup) (z v : ℕ) :
    (M.map fun y => if z = y then v else 0).sum = if z ∈ M then v else 0 := by
  induction M with
  | nil => simp
  | cons a M ih =>
    obtain ⟨ha, hM'⟩ := List.nodup_cons.mp hM
    by_cases h : z = a
    · subst h
      simp [ih hM', ha]
    · simp [h, ih hM']

theorem sum_const (M : List ℕ) (c : ℕ) : (M.map fun _ => c).sum = M.length * c := by
  induction M with
  | nil => simp
  | cons a M ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem reports_cons_same' (k a : ℕ) (p s : Word) :
    reports k (a::p) (a::s) = reports k p s := by
  cases k <;> rw [reports, reports] <;> simp [strip]

theorem reports_nil (k : ℕ) (s : Word) : reports k [] s = 1 := by
  cases k <;> simp [reports, strip]

theorem reports_zero_nil (x : ℕ) (xs : Word) : reports 0 (x::xs) [] = 0 := by
  simp [reports, strip]

theorem reports_zero_ne {x y : ℕ} (h : x ≠ y) (xs ys : Word) :
    reports 0 (x::xs) (y::ys) = 0 := by
  simp [reports, strip, h]

theorem reports_succ_nil (k x : ℕ) (xs : Word) :
    reports (k+1) (x::xs) [] = reports k xs [] := by
  simp [reports, strip]

theorem reports_succ_ne {x y : ℕ} (h : x ≠ y) (k : ℕ) (xs ys : Word) :
    reports (k+1) (x::xs) (y::ys) =
      reports k xs (y::ys) + reports k (x::xs) ys + reports k xs ys := by
  simp [reports, strip, h]

theorem tied_eq' (k : ℕ) (p s : Word) : tied k p s = reports (k+1) p s := by
  cases p with
  | nil => rw [reports]; simp [tied,strip]
  | cons x p =>
    cases s with
    | nil => rw [reports]; simp [tied,strip]
    | cons y s =>
      by_cases h : x = y
      · subst y
        rw [reports_cons_same']
        simp [tied]
      · rw [reports]
        simp [strip, tied, h]

theorem hits_nil (k : ℕ) (s : Word) : HammingDispatch.hits k [] s = 1 := by
  simp [HammingDispatch.hits]

theorem hits_row_nil (k x : ℕ) (xs : Word) : HammingDispatch.hits k (x::xs) [] = 0 := by
  simp [HammingDispatch.hits]

theorem hits_same (k x : ℕ) (xs zs : Word) :
    HammingDispatch.hits k (x::xs) (x::zs) = HammingDispatch.hits k xs zs := by
  cases k <;> simp [HammingDispatch.hits]

theorem hits_ne_zero {x z : ℕ} (h : x ≠ z) (xs zs : Word) :
    HammingDispatch.hits 0 (x::xs) (z::zs) = 0 := by
  simp [HammingDispatch.hits, h]

theorem hits_ne_succ {x z : ℕ} (h : x ≠ z) (k : ℕ) (xs zs : Word) :
    HammingDispatch.hits (k+1) (x::xs) (z::zs) = HammingDispatch.hits k xs zs := by
  simp [HammingDispatch.hits, h]

theorem tiedHits_eq (k : ℕ) (p s : Word) :
    HammingDispatch.tiedHits k p s = HammingDispatch.hits (k+1) p s := by
  cases p with
  | nil => simp [HammingDispatch.tiedHits, hits_nil]
  | cons x p =>
    cases s with
    | nil => simp [HammingDispatch.tiedHits, hits_row_nil]
    | cons y s =>
      by_cases h : x = y
      · subst h; simp [HammingDispatch.tiedHits, hits_same]
      · simp [HammingDispatch.tiedHits, h, hits_ne_succ h]

theorem alpha_alphabetOf (ys : List Entry) : Alpha (alphabetOf ys) ys := by
  intro e he a ha
  simp only [alphabetOf, List.mem_dedup, List.mem_flatMap]
  exact ⟨e, he, ha⟩

theorem nodup_alphabetOf (ys : List Entry) : (alphabetOf ys).Nodup := List.nodup_dedup _

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

theorem zero_exact (id : ℕ) : ∀ (P : Word) (ys : List Entry),
    zeroLevel id P ys = tally id (reports 0 P) ys := by
  intro P
  induction P with
  | nil =>
    intro ys
    rw [zeroLevel]
    exact tally_congr id ys (fun e _ => (reports_nil 0 e.2).symm)
  | cons x xs ih =>
    intro ys
    rw [zeroLevel, ih, tally_tails]
    apply tally_congr
    intro e _
    rcases e with ⟨i, w⟩
    cases w with
    | nil => simp [tailFn, reports_zero_nil]
    | cons z zs =>
      by_cases h : z = x
      · subst h
        simp [tailFn, reports_cons_same']
      · simp [tailFn, h, reports_zero_ne (Ne.symm h)]

theorem mis_group (id : ℕ) (L : List ℕ) (k x : ℕ) (xs : Word)
    (prev : Word → List Entry → ℕ)
    (hprev : ∀ P ys, Alpha L ys → prev P ys = tally id (reports k P) ys)
    (ys : List Entry) (hys : Alpha L ys) (y : ℕ) :
    prev xs (withHead y ys) + prev (x::xs) (tails y ys) + prev xs (tails y ys) =
      tally id (misRow k x xs y) ys := by
  rw [hprev xs _ (alpha_withHead hys y), hprev (x::xs) _ (alpha_tails hys y),
    hprev xs _ (alpha_tails hys y), tally_withHead, tally_tails, tally_tails,
    ← tally_add, ← tally_add]
  apply tally_congr
  intro e _
  rcases e with ⟨i, w⟩
  cases w with
  | nil => simp [headFn, tailFn, misRow]
  | cons z zs =>
    by_cases h : z = y
    · simp [headFn, tailFn, misRow, h]
    · simp [headFn, tailFn, misRow, h]

theorem row_succ (L : List ℕ) (hL : L.Nodup) (k x : ℕ) (xs w : Word)
    (hw : ∀ a ∈ w, a ∈ L) :
    tailFn x (reports (k+1) xs) w + (if w.isEmpty then reports k xs [] else 0) +
      ((L.filter fun y => y ≠ x).map fun y => misRow k x xs y w).sum
    = reports (k+1) (x::xs) w := by
  cases w with
  | nil => simp [tailFn, misRow, reports_succ_nil]
  | cons z zs =>
    have hz : z ∈ L := hw z (by simp)
    have hsum : ((L.filter fun y => y ≠ x).map fun y => misRow k x xs y (z::zs)).sum =
        if z ∈ L.filter (fun y => y ≠ x)
        then reports k xs (z::zs) + reports k (x::xs) zs + reports k xs zs else 0 := by
      have := sum_ite_mem (L.filter fun y => y ≠ x) (hL.filter _) z
        (reports k xs (z::zs) + reports k (x::xs) zs + reports k xs zs)
      simpa [misRow] using this
    by_cases hx : z = x
    · subst hx
      rw [hsum]; simp [tailFn, reports_cons_same']
    · have hm : z ∈ L.filter (fun y => y ≠ x) := by simp [hz, hx]
      rw [reports_succ_ne (fun h => hx h.symm) k xs zs]
      rw [hsum, if_pos hm]; simp [tailFn, hx]

theorem step_exact (id : ℕ) (L : List ℕ) (hL : L.Nodup) (k : ℕ)
    (prev : Word → List Entry → ℕ)
    (hprev : ∀ P ys, Alpha L ys → prev P ys = tally id (reports k P) ys) :
    ∀ (P : Word) (ys : List Entry), Alpha L ys →
      stepLevel id L k prev P ys = tally id (reports (k+1) P) ys := by
  intro P
  induction P with
  | nil =>
    intro ys _
    rw [stepLevel]
    exact tally_congr id ys (fun e _ => (reports_nil (k+1) e.2).symm)
  | cons x xs ih =>
    intro ys hys
    have h1 := ih (tails x ys) (alpha_tails hys x)
    have h3 : ((L.filter fun y => y ≠ x).map fun y =>
        prev xs (withHead y ys) + prev (x::xs) (tails y ys) + prev xs (tails y ys)).sum =
        tally id (fun w => ((L.filter fun y => y ≠ x).map fun y => misRow k x xs y w).sum) ys := by
      rw [← sum_tally]
      congr 1
      apply List.map_congr_left
      intro y _
      exact mis_group id L k x xs prev hprev ys hys y
    rw [stepLevel, h1, h3, tally_tails, tally_empty, ← tally_add, ← tally_add]
    apply tally_congr
    intro e he
    exact row_succ L hL k x xs e.2 (hys e he)

theorem gr_exact (id : ℕ) (L : List ℕ) (hL : L.Nodup) :
    ∀ (k : ℕ) (P : Word) (ys : List Entry), Alpha L ys →
      gr id L k P ys = tally id (reports k P) ys := by
  intro k
  induction k with
  | zero => intro P ys _; rw [gr]; exact zero_exact id P ys
  | succ k ih => intro P ys hys; rw [gr]; exact step_exact id L hL k (gr id L k) ih P ys hys

theorem grH_exact (id : ℕ) (L : List ℕ) (hL : L.Nodup) :
    ∀ (P : Word) (k : ℕ) (ys : List Entry), Alpha L ys →
      grH id L P k ys = tally id (HammingDispatch.hits k P) ys := by
  intro P
  induction P with
  | nil =>
    intro k ys _
    rw [grH]
    exact tally_congr id ys (fun e _ => (hits_nil k e.2).symm)
  | cons x xs ih =>
    intro k ys hys
    cases k with
    | zero =>
      rw [grH, ih 0 (tails x ys) (alpha_tails hys x), tally_tails]
      apply tally_congr
      intro e _
      rcases e with ⟨i, w⟩
      cases w with
      | nil => simp [tailFn, hits_row_nil]
      | cons z zs =>
        by_cases h : z = x
        · subst h; simp [tailFn, hits_same]
        · simp [tailFn, h, hits_ne_zero (Ne.symm h)]
    | succ k =>
      have h2 : ((L.filter fun y => y ≠ x).map fun y => grH id L xs k (tails y ys)).sum =
          tally id (fun w => ((L.filter fun y => y ≠ x).map fun y =>
            tailFn y (HammingDispatch.hits k xs) w).sum) ys := by
        rw [← sum_tally]
        congr 1
        apply List.map_congr_left
        intro y _
        rw [ih k (tails y ys) (alpha_tails hys y), tally_tails]
      rw [grH, ih (k+1) (tails x ys) (alpha_tails hys x), h2, tally_tails, ← tally_add]
      apply tally_congr
      intro e he
      rcases e with ⟨i, w⟩
      cases w with
      | nil => simp [tailFn, hits_row_nil]
      | cons z zs =>
        have hz : z ∈ L := hys (i, z::zs) he z (by simp)
        have hsum : ((L.filter fun y => y ≠ x).map fun y =>
            tailFn y (HammingDispatch.hits k xs) (z::zs)).sum =
            if z ∈ L.filter (fun y => y ≠ x) then HammingDispatch.hits k xs zs else 0 := by
          have := sum_ite_mem (L.filter fun y => y ≠ x) (hL.filter _) z
            (HammingDispatch.hits k xs zs)
          simpa [tailFn] using this
        by_cases hx : z = x
        · subst hx
          rw [hsum]; simp [tailFn, hits_same]
        · have hm : z ∈ L.filter (fun y => y ≠ x) := by simp [hz, hx]
          rw [hsum, if_pos hm]; simp [tailFn, hx, hits_ne_succ (Ne.symm hx)]

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting

theorem eqCountE_eq (k id : ℕ) (r p : Word) (E : List Entry) :
    eqCountE k id r p E = tally id (atQuery true k r p) E := by
  unfold eqCountE
  rw [gr_exact id _ (nodup_alphabetOf _) _ _ _ (alpha_alphabetOf _), dropRows, tally_dropRows]
  apply tally_congr
  intro e _
  simp [atQuery, tied_eq']

theorem eqCountH_eq (k id : ℕ) (r p : Word) (E : List Entry) :
    eqCountH k id r p E = tally id (atQuery false k r p) E := by
  unfold eqCountH
  rw [grH_exact id _ (nodup_alphabetOf _) _ _ _ (alpha_alphabetOf _), dropRows, tally_dropRows]
  apply tally_congr
  intro e _
  simp [atQuery, tiedHits_eq]

theorem eqCount_eq (edit : Bool) (k id : ℕ) (r p : Word) (E : List Entry) :
    eqCount edit k id r p E = tally id (atQuery edit k r p) E := by
  cases edit
  · simpa [eqCount] using eqCountH_eq k id r p E
  · simpa [eqCount] using eqCountE_eq k id r p E

theorem direct2_eq (edit : Bool) (k id : ℕ) (r p : Word) (bs : List Bucket) (g : Route) :
    direct2 edit k id r p bs g = direct edit k id r p bs g := by
  unfold direct2 direct
  rw [eqCount_eq]

theorem search2_eq (edit : Bool) (id : ℕ) (k : ℕ) :
    ∀ (p : Word) (xs : List Entry), search2 edit id k p xs = search edit id k p xs := by
  induction k with
  | zero => intro p xs; rfl
  | succ k ih =>
    intro p xs
    simp only [search, search2, direct2_eq, ih]

theorem search2_exact (buckets : BucketLaw) (edit : Bool) (k id : ℕ) (p : Word)
    (xs : List Entry) :
    search2 edit id k p xs = tally id (score edit k p) xs := by
  rw [search2_eq, search_exact buckets]

theorem search2_oracle (buckets : BucketLaw) (edit : Bool) (k id : ℕ)
    (r p : Word) (corpus : Corpus) (db : Dictionary) :
    search2 edit id (k+1) p (entries corpus db) =
      layer edit k r p (catalog r corpus db) id := by
  rw [search2_eq, search_oracle buckets]

theorem per_label2 (buckets : BucketLaw) (greedy : GreedyLaw) (edit : Bool) (k id : ℕ)
    (p : Word) (corpus : Corpus) (db : Dictionary) (hu : (db.map Prod.fst).Nodup) :
    (0 < search2 edit id k p (entries corpus db) ↔
      ∃ i, (id,i) ∈ db ∧ prefixMatches edit k p (wordAt corpus i)) ∧
    search2 edit id k p (entries corpus db) ≤ PairedResources.duplicates edit k := by
  rw [search2_eq]
  exact per_label buckets greedy edit k id p corpus db hu

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

theorem zeroWork_eq : ∀ P : Word, zeroWork P = P.length + 1 := by
  intro P
  induction P with
  | nil => rfl
  | cons x xs ih => rw [zeroWork, ih, List.length_cons]; omega

theorem Wstep_mono (σ : ℕ) (prev : ℕ → ℕ) (m : ℕ) : Wstep σ prev m ≤ Wstep σ prev (m+1) := by
  simp only [Wstep]; omega

theorem W_pos (σ : ℕ) : ∀ k m, 1 ≤ W σ k m := by
  intro k
  cases k with
  | zero => intro m; simp [W]
  | succ k => intro m; cases m <;> simp [W, Wstep] <;> omega

theorem W_step_mono (σ : ℕ) : ∀ k m, W σ k m ≤ W σ k (m+1) := by
  intro k
  cases k with
  | zero => intro m; simp [W]
  | succ k => intro m; exact Wstep_mono σ (W σ k) m

theorem Wstep_le (σ : ℕ) (prev : ℕ → ℕ) (hm : ∀ m, prev m ≤ prev (m+1))
    (hp : ∀ m, 1 ≤ prev m) :
    ∀ m, Wstep σ prev m ≤ (m+1)*(4*σ+1)*prev m := by
  intro m
  induction m with
  | zero =>
    have h0 := Nat.mul_le_mul (show 1 ≤ 4*σ+1 by omega) (hp 0)
    simp only [Wstep]
    nlinarith [h0]
  | succ m ih =>
    have h1 := hm m
    have h2 := hp m
    have h3 := hp (m+1)
    have a1 : σ * prev m ≤ σ * prev (m+1) := Nat.mul_le_mul_left σ h1
    have a2 : σ * 1 ≤ σ * prev (m+1) := Nat.mul_le_mul_left σ h3
    have e1 : (m+1)*(4*σ+1)*prev m ≤ (m+1)*(4*σ+1)*prev (m+1) := Nat.mul_le_mul_left _ h1
    simp only [Wstep]
    nlinarith [ih, e1, a1, a2, h3]

theorem W_le (σ : ℕ) : ∀ k m, W σ k m ≤ (m+1)^(k+1) * (4*σ+1)^k := by
  intro k
  induction k with
  | zero => intro m; simp [W]
  | succ k ih =>
    intro m
    have h := Wstep_le σ (W σ k) (W_step_mono σ k) (W_pos σ k) m
    have h2 : (m+1)*(4*σ+1)*W σ k m ≤ (m+1)*(4*σ+1)*((m+1)^(k+1) * (4*σ+1)^k) :=
      Nat.mul_le_mul_left _ (ih m)
    have e : (m+1)*(4*σ+1)*((m+1)^(k+1) * (4*σ+1)^k) = (m+1)^(k+1+1) * (4*σ+1)^(k+1) := by
      ring
    calc W σ (k+1) m = Wstep σ (W σ k) m := rfl
      _ ≤ (m+1)*(4*σ+1)*W σ k m := h
      _ ≤ (m+1)*(4*σ+1)*((m+1)^(k+1) * (4*σ+1)^k) := h2
      _ = (m+1)^(k+1+1) * (4*σ+1)^(k+1) := e

theorem grWork_le (L : List ℕ) : ∀ (k : ℕ) (P : Word), grWork L k P ≤ W L.length k P.length := by
  intro k
  induction k with
  | zero => intro P; simp [grWork, W, zeroWork_eq]
  | succ k ih =>
    intro P
    induction P with
    | nil => simp [grWork, W, stepWork, Wstep]
    | cons x xs ihP =>
      simp only [grWork, W, stepWork, Wstep, List.length_cons] at ihP ⊢
      have hxs := ih xs
      have hx := ih (x::xs)
      simp only [List.length_cons] at hx
      have hs : ((L.filter fun y => y ≠ x).map fun _ =>
          1 + grWork L k xs + grWork L k (x::xs) + grWork L k xs).sum ≤
          L.length * (1 + W L.length k xs.length + W L.length k (xs.length+1) +
            W L.length k xs.length) := by
        rw [sum_const]
        exact Nat.mul_le_mul (List.length_filter_le _ _) (by omega)
      nlinarith [ihP, hs]

theorem WH_pos (σ : ℕ) : ∀ k m, 1 ≤ WH σ k m := by
  intro k m
  cases m with
  | zero => simp [WH]
  | succ m => cases k <;> simp [WH] <;> omega

theorem WH_mono (σ : ℕ) : ∀ k m, WH σ k m ≤ WH σ k (m+1) := by
  intro k m
  cases k <;> simp [WH] <;> omega

theorem WH_succ_le (σ : ℕ) (k : ℕ) :
    ∀ m, WH σ (k+1) m ≤ (m+1)*(2*σ+1)*WH σ k m := by
  intro m
  induction m with
  | zero =>
    have h0 := Nat.mul_le_mul (show 1 ≤ 2*σ+1 by omega) (WH_pos σ k 0)
    simp only [WH]
    nlinarith [h0]
  | succ m ih =>
    have h1 := WH_mono σ k m
    have h3 := WH_pos σ k (m+1)
    have a1 : σ * WH σ k m ≤ σ * WH σ k (m+1) := Nat.mul_le_mul_left σ h1
    have a2 : σ * 1 ≤ σ * WH σ k (m+1) := Nat.mul_le_mul_left σ h3
    have e1 : (m+1)*(2*σ+1)*WH σ k m ≤ (m+1)*(2*σ+1)*WH σ k (m+1) :=
      Nat.mul_le_mul_left _ h1
    simp only [WH]
    nlinarith [ih, e1, a1, a2, h3]

theorem WH_le (σ : ℕ) : ∀ k m, WH σ k m ≤ (m+1)^(k+1) * (2*σ+1)^k := by
  intro k
  induction k with
  | zero =>
    intro m
    induction m with
    | zero => simp [WH]
    | succ m ih => simp only [WH]; simp at ih ⊢ <;> omega
  | succ k ih =>
    intro m
    have h := WH_succ_le σ k m
    have h2 : (m+1)*(2*σ+1)*WH σ k m ≤ (m+1)*(2*σ+1)*((m+1)^(k+1) * (2*σ+1)^k) :=
      Nat.mul_le_mul_left _ (ih m)
    have e : (m+1)*(2*σ+1)*((m+1)^(k+1) * (2*σ+1)^k) = (m+1)^(k+1+1) * (2*σ+1)^(k+1) := by
      ring
    calc WH σ (k+1) m ≤ (m+1)*(2*σ+1)*WH σ k m := h
      _ ≤ (m+1)*(2*σ+1)*((m+1)^(k+1) * (2*σ+1)^k) := h2
      _ = (m+1)^(k+1+1) * (2*σ+1)^(k+1) := e

theorem grHWork_le (L : List ℕ) :
    ∀ (P : Word) (k : ℕ), grHWork L P k ≤ WH L.length k P.length := by
  intro P
  induction P with
  | nil => intro k; simp [grHWork, WH]
  | cons x xs ih =>
    intro k
    cases k with
    | zero => simp only [grHWork, List.length_cons, WH]; have := ih 0; omega
    | succ k =>
      simp only [grHWork, List.length_cons, WH]
      have h1 := ih (k+1)
      have h2 := ih k
      have hs : ((L.filter fun y => y ≠ x).map fun _ => 1 + grHWork L xs k).sum ≤
          L.length * (1 + WH L.length k xs.length) := by
        rw [sum_const]
        exact Nat.mul_le_mul (List.length_filter_le _ _) (by omega)
      nlinarith [h1, hs]

theorem alphabet_le (σ d : ℕ) (E : List Entry) (h : ∀ e ∈ E, ∀ a ∈ e.2, a < σ) :
    (alphabetOf (dropRows d E)).length ≤ σ := by
  have hsub : alphabetOf (dropRows d E) ⊆ List.range σ := by
    intro a ha
    simp only [alphabetOf, List.mem_dedup, List.mem_flatMap, dropRows, List.mem_map] at ha
    obtain ⟨w, ⟨e, he, rfl⟩, haw⟩ := ha
    exact List.mem_range.mpr (h e he a (List.mem_of_mem_drop haw))
  have := ((nodup_alphabetOf (dropRows d E)).subperm hsub).length_le
  simpa using this

theorem eqWork_le (edit : Bool) (σ k : ℕ) (r p : Word) (E : List Entry)
    (h : ∀ e ∈ E, ∀ a ∈ e.2, a < σ) :
    eqWork edit k r p E ≤ (p.length+1)^(k+2) * (4*σ+1)^(k+1) := by
  have hL := alphabet_le σ (lcp r p) E h
  have hm : (p.drop (lcp r p)).length ≤ p.length := by simp
  have hpow : ∀ (a b e : ℕ), a ≤ b → a^e ≤ b^e := fun a b e h => Nat.pow_le_pow_left h e
  have hmm : (p.drop (lcp r p)).length + 1 ≤ p.length + 1 := by omega
  cases edit with
  | true =>
    simp only [eqWork, if_true]
    calc _ ≤ W _ (k+1) (p.drop (lcp r p)).length := grWork_le _ _ _
      _ ≤ ((p.drop (lcp r p)).length+1)^(k+1+1) *
            (4*(alphabetOf (dropRows (lcp r p) E)).length+1)^(k+1) := W_le _ _ _
      _ ≤ (p.length+1)^(k+2) * (4*σ+1)^(k+1) :=
          Nat.mul_le_mul (hpow _ _ _ hmm) (hpow _ _ _ (by omega))
  | false =>
    simp only [eqWork, Bool.false_eq_true, if_false]
    calc _ ≤ WH _ (k+1) (p.drop (lcp r p)).length := grHWork_le _ _ _
      _ ≤ ((p.drop (lcp r p)).length+1)^(k+1+1) *
            (2*(alphabetOf (dropRows (lcp r p) E)).length+1)^(k+1) := WH_le _ _ _
      _ ≤ (p.length+1)^(k+2) * (4*σ+1)^(k+1) :=
          Nat.mul_le_mul (hpow _ _ _ hmm) (hpow _ _ _ (by omega))

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

theorem leafSum_append (id : ℕ) (a b : List Leaf) :
    leafSum id (a ++ b) = leafSum id a + leafSum id b := by
  simp [leafSum]

theorem leafSum_flatMap (id : ℕ) (M : List ℕ) (f : ℕ → List Leaf) :
    leafSum id (M.flatMap f) = (M.map fun y => leafSum id (f y)).sum := by
  induction M with
  | nil => rfl
  | cons y M ih => rw [List.flatMap_cons, leafSum_append, ih, List.map_cons, List.sum_cons]

theorem tally_const_mul (id v : ℕ) (ys : List Entry) :
    tally id (fun _ => v) ys = v * tally id (fun _ => 1) ys := by
  induction ys with
  | nil => simp [tally]
  | cons e ys ih =>
    rw [tally_cons, tally_cons, ih]
    by_cases h : e.1 = id <;> simp [h, Nat.mul_add]

theorem zeroLeaves_sum (id : ℕ) : ∀ (P : Word) (ys : List Entry),
    leafSum id (zeroLeaves P ys) = zeroLevel id P ys := by
  intro P
  induction P with
  | nil => intro ys; simp [zeroLeaves, zeroLevel, leafSum]
  | cons x xs ih => intro ys; rw [zeroLeaves, zeroLevel, ih]

theorem stepLeaves_sum (id : ℕ) (L : List ℕ) (k : ℕ)
    (prevL : Word → List Entry → List Leaf) (prev : Word → List Entry → ℕ)
    (h : ∀ P ys, leafSum id (prevL P ys) = prev P ys) :
    ∀ (P : Word) (ys : List Entry),
      leafSum id (stepLeaves L k prevL P ys) = stepLevel id L k prev P ys := by
  intro P
  induction P with
  | nil => intro ys; simp [stepLeaves, stepLevel, leafSum]
  | cons x xs ih =>
    intro ys
    have hmid : leafSum id [(reports k xs [], emptyRows ys)] =
        tally id (fun _ => reports k xs []) (emptyRows ys) := by
      rw [tally_const_mul]
      simp [leafSum]
    have hfl : leafSum id ((L.filter fun y => y ≠ x).flatMap fun y =>
        prevL xs (withHead y ys) ++ prevL (x::xs) (tails y ys) ++ prevL xs (tails y ys)) =
        ((L.filter fun y => y ≠ x).map fun y =>
          prev xs (withHead y ys) + prev (x::xs) (tails y ys) + prev xs (tails y ys)).sum := by
      rw [leafSum_flatMap]
      congr 1
      apply List.map_congr_left
      intro y _
      rw [leafSum_append, leafSum_append, h, h, h]
    rw [stepLeaves, stepLevel, leafSum_append, leafSum_append, ih, hmid, hfl]

theorem grLeaves_sum (id : ℕ) (L : List ℕ) :
    ∀ (k : ℕ) (P : Word) (ys : List Entry), leafSum id (grLeaves L k P ys) = gr id L k P ys := by
  intro k
  induction k with
  | zero => intro P ys; rw [grLeaves, gr]; exact zeroLeaves_sum id P ys
  | succ k ih =>
    intro P ys; rw [grLeaves, gr]
    exact stepLeaves_sum id L k (grLeaves L k) (gr id L k) ih P ys

theorem grLeaves_length_le (L : List ℕ) :
    ∀ (k : ℕ) (P : Word) (ys : List Entry), (grLeaves L k P ys).length ≤ grWork L k P := by
  intro k
  induction k with
  | zero =>
    intro P
    induction P with
    | nil => intro ys; simp [grLeaves, grWork, zeroLeaves, zeroWork]
    | cons x xs ih =>
      intro ys
      have := ih (tails x ys)
      simp only [grLeaves, grWork, zeroLeaves, zeroWork] at this ⊢
      omega
  | succ k ih =>
    intro P
    induction P with
    | nil => intro ys; simp [grLeaves, grWork, stepLeaves, stepWork]
    | cons x xs ihP =>
      intro ys
      have h1 := ihP (tails x ys)
      simp only [grLeaves, grWork, stepLeaves, stepWork] at h1 ⊢
      rw [List.length_append, List.length_append, List.length_flatMap]
      have hs : ((L.filter fun y => y ≠ x).map fun y =>
          (grLeaves L k xs (withHead y ys) ++ grLeaves L k (x::xs) (tails y ys) ++
            grLeaves L k xs (tails y ys)).length).sum ≤
          ((L.filter fun y => y ≠ x).map fun _ =>
            1 + grWork L k xs + grWork L k (x::xs) + grWork L k xs).sum := by
        apply List.sum_le_sum
        intro y _
        simp only [List.length_append]
        have a := ih xs (withHead y ys)
        have b := ih (x::xs) (tails y ys)
        have c := ih xs (tails y ys)
        omega
      simp only [List.length_cons, List.length_nil]
      omega

theorem reports_empty (xs : Word) : ∀ k, reports k xs [] = if xs.length ≤ k then 1 else 0 := by
  induction xs with
  | nil => intro k; simp [reports_nil]
  | cons x xs ih =>
    intro k
    cases k with
    | zero => simp [reports_zero_nil]
    | succ k => rw [reports_succ_nil, ih k]; simp

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

theorem eqCountE_leaves (k id : ℕ) (r p : Word) (E : List Entry) :
    eqCountE k id r p E =
      leafSum id (grLeaves (alphabetOf (dropRows (lcp r p) E)) (k+1) (p.drop (lcp r p))
        (dropRows (lcp r p) E)) := by
  unfold eqCountE
  rw [grLeaves_sum]

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open PairedStaticRectangles WeightedGroups GroupRouting

theorem selected_nil (xs : List ℕ) : selected [] xs = [] := by simp [selected]

theorem selected_cons (q : Interval) (rs : List Interval) (xs : List ℕ) :
    selected (q :: rs) xs = select q xs ++ selected rs xs := by simp [selected]

theorem selected_append (a b : List Interval) (xs : List ℕ) :
    selected (a ++ b) xs = selected a xs ++ selected b xs := by simp [selected]

theorem cnt_append (a b : List Interval) (labels : List ℕ) (id : ℕ) :
    cnt (a ++ b) labels id = cnt a labels id + cnt b labels id := by
  simp [cnt, selected_append]

theorem terminalRanks_append (a b : List ℕ) (id : ℕ) :
    terminalRanks (a ++ b) id =
      terminalRanks a id ++ (terminalRanks b id).map (fun j => a.length + j) := by
  unfold terminalRanks
  rw [List.length_append, List.range_add, List.filter_append, List.filter_map]
  congr 1
  · apply List.filter_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp [List.getElem?_append_left hj']
  · congr 1
    apply List.filter_congr
    intro j _
    simp [List.getElem?_append_right (Nat.le_add_right _ _)]

theorem mem_terminalRanks_lt {labels : List ℕ} {id x : ℕ} (h : x ∈ terminalRanks labels id) :
    x < labels.length := by
  unfold terminalRanks at h
  exact List.mem_range.mp (List.mem_of_mem_filter h)

theorem select_shift (o : ℕ) (q : Interval) (xs : List ℕ) :
    select (o + q.1, o + q.2) (xs.map (fun j => o + j)) = (select q xs).map (fun j => o + j) := by
  unfold select
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro j _
  have h : In (o + q.1, o + q.2) (o + j) ↔ In q j := by
    unfold In
    dsimp only
    omega
  simp only [Function.comp_apply]
  exact decide_eq_decide.mpr h

theorem selected_shift (o : ℕ) (rs : List Interval) (xs : List ℕ) :
    selected (shiftBy o rs) (xs.map (fun j => o + j)) = (selected rs xs).map (fun j => o + j) := by
  induction rs with
  | nil => simp [shiftBy, selected_nil]
  | cons q rs ih =>
    rw [show shiftBy o (q :: rs) = (o + q.1, o + q.2) :: shiftBy o rs from rfl,
      selected_cons, selected_cons, ih, select_shift, List.map_append]

theorem selected_length_append (qs : List Interval) (a b : List ℕ) :
    (selected qs (a ++ b)).length = (selected qs a).length + (selected qs b).length := by
  induction qs with
  | nil => simp [selected_nil]
  | cons q qs ih =>
    rw [selected_cons, selected_cons, selected_cons, List.length_append, List.length_append,
      List.length_append, ih]
    have : select q (a ++ b) = select q a ++ select q b := by
      unfold select
      exact List.filter_append _ _
    rw [this, List.length_append]
    omega

theorem selected_eq_nil (qs : List Interval) (xs : List ℕ)
    (h : ∀ q ∈ qs, ∀ x ∈ xs, ¬ In q x) : selected qs xs = [] := by
  induction qs with
  | nil => exact selected_nil xs
  | cons q qs ih =>
    rw [selected_cons, ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    have : select q xs = [] := by
      unfold select
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simpa using h q (List.mem_cons_self ..) x hx
    rw [this]
    rfl

theorem cnt_block (pre ch post : List ℕ) (rs : List Interval) (id : ℕ)
    (hv : ∀ q ∈ rs, q.1 ≤ q.2 ∧ q.2 < ch.length) :
    cnt (shiftBy pre.length rs) (pre ++ ch ++ post) id = cnt rs ch id := by
  have e : terminalRanks (pre ++ ch ++ post) id =
      terminalRanks pre id ++ (terminalRanks ch id).map (fun j => pre.length + j) ++
        (terminalRanks post id).map (fun j => (pre ++ ch).length + j) := by
    rw [terminalRanks_append, terminalRanks_append]
  have hA : selected (shiftBy pre.length rs) (terminalRanks pre id) = [] := by
    apply selected_eq_nil
    intro q hq x hx
    obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
    have := mem_terminalRanks_lt hx
    simp only [In]
    omega
  have hC : selected (shiftBy pre.length rs)
      ((terminalRanks post id).map (fun j => (pre ++ ch).length + j)) = [] := by
    apply selected_eq_nil
    intro q hq x hx
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have := hv q' hq'
    simp only [In, List.length_append]
    omega
  unfold cnt
  rw [e, selected_length_append, selected_length_append, hA, hC, selected_shift,
    List.length_map]
  simp

theorem seg {pre ch post L : List ℕ} {o : ℕ} (hL : L = pre ++ ch ++ post) (ho : o = pre.length)
    (rs : List Interval) (id : ℕ) (hv : ∀ x ∈ rs, x.1 ≤ x.2 ∧ x.2 < ch.length) :
    (∀ x ∈ shiftBy o rs, x.1 ≤ x.2 ∧ x.2 < L.length) ∧
      cnt (shiftBy o rs) L id = cnt rs ch id := by
  subst hL
  subst ho
  refine ⟨?_, cnt_block pre ch post rs id hv⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := hv y hy
  show pre.length + y.1 ≤ pre.length + y.2 ∧ pre.length + y.2 < (pre ++ ch ++ post).length
  simp only [List.length_append]
  omega

theorem route_node_lt {q : ℕ} {a b : Tree} {t : Item} (h : q < t.1) :
    route q (.node a t b) =
      ⟨(route q a).lower, (route q a).equal, (route q a).upper ++ [.one t, .sub b],
        (route q a).steps + 1⟩ := by
  simp [route, h]

theorem route_node_gt {q : ℕ} {a b : Tree} {t : Item} (h : t.1 < q) :
    route q (.node a t b) =
      ⟨[.sub a, .one t] ++ (route q b).lower, (route q b).equal, (route q b).upper,
        (route q b).steps + 1⟩ := by
  have h' : ¬ q < t.1 := by omega
  simp [route, h, h']

theorem route_node_eq {q : ℕ} {a b : Tree} {t : Item} (h : t.1 = q) :
    route q (.node a t b) = ⟨[.sub a], some t, [.sub b], 1⟩ := by
  have h1 : ¬ q < t.1 := by omega
  have h2 : ¬ t.1 < q := by omega
  simp [route, h1, h2]

theorem emitRoute_spec (K : Kids) (id : ℕ) (lo up : List Item → ℕ) (hK : KidsSpec K id lo up)
    (q : ℕ) (tr : Tree) :
    (∀ x ∈ emitRoute K q tr, x.1 ≤ x.2 ∧ x.2 < (region K tr).length) ∧
    cnt (emitRoute K q tr) (region K tr) id =
      ((route q tr).lower.map fun t => lo (members t)).sum +
      ((route q tr).upper.map fun t => up (members t)).sum := by
  induction tr with
  | empty => simp [emitRoute, region, route, cnt, selected]
  | node a t b iha ihb =>
    obtain ⟨va, ca⟩ := iha
    obtain ⟨vb, cb⟩ := ihb
    by_cases h1 : q < t.1
    · 
      obtain ⟨v1, c1⟩ := seg (L := region K (.node a t b))
        (pre := K.blk [t] ++ K.blk (contents a) ++ K.blk (contents b)) (ch := region K a)
        (post := region K b) (o := (K.blk [t] ++ K.blk (contents a) ++ K.blk (contents b)).length)
        rfl rfl (emitRoute K q a) id va
      obtain ⟨v2, c2⟩ := seg (L := region K (.node a t b))
        (pre := K.lo [t]) (ch := K.up [t])
        (post := K.blk (contents a) ++ K.blk (contents b) ++ region K a ++ region K b)
        (o := (K.lo [t]).length)
        (by simp [region, Kids.blk, List.append_assoc]) rfl (K.upE [t]) id (hK.upValid [t])
      obtain ⟨v3, c3⟩ := seg (L := region K (.node a t b))
        (pre := K.blk [t] ++ K.blk (contents a) ++ K.lo (contents b)) (ch := K.up (contents b))
        (post := region K a ++ region K b)
        (o := (K.blk [t] ++ K.blk (contents a) ++ K.lo (contents b)).length)
        (by simp [region, Kids.blk, List.append_assoc]) rfl (K.upE (contents b)) id
        (hK.upValid _)
      rw [route_node_lt h1]
      simp only [emitRoute, if_pos h1]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact v1 x hx
        · exact v2 x hx
        · exact v3 x hx
      · rw [cnt_append, cnt_append, c1, c2, c3, hK.upCnt, hK.upCnt, ca]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, members]
        omega
    · by_cases h2 : t.1 < q
      · obtain ⟨v1, c1⟩ := seg (L := region K (.node a t b))
          (pre := K.blk [t]) (ch := K.lo (contents a))
          (post := K.up (contents a) ++ K.blk (contents b) ++ region K a ++ region K b)
          (o := (K.blk [t]).length)
          (by simp [region, Kids.blk, List.append_assoc]) rfl (K.loE (contents a)) id
          (hK.loValid _)
        obtain ⟨v2, c2⟩ := seg (L := region K (.node a t b))
          (pre := ([] : List ℕ)) (ch := K.lo [t])
          (post := K.up [t] ++ K.blk (contents a) ++ K.blk (contents b) ++ region K a ++
            region K b)
          (o := 0)
          (by simp [region, Kids.blk, List.append_assoc]) rfl (K.loE [t]) id (hK.loValid _)
        obtain ⟨v3, c3⟩ := seg (L := region K (.node a t b))
          (pre := K.blk [t] ++ K.blk (contents a) ++ K.blk (contents b) ++ region K a)
          (ch := region K b) (post := ([] : List ℕ))
          (o := (K.blk [t] ++ K.blk (contents a) ++ K.blk (contents b) ++ region K a).length)
          (by simp [region]) rfl (emitRoute K q b) id vb
        rw [route_node_gt h2]
        simp only [emitRoute, if_neg h1, if_pos h2]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact v1 x hx
          · exact v2 x hx
          · exact v3 x hx
        · rw [cnt_append, cnt_append, c1, c2, c3, hK.loCnt, hK.loCnt, cb]
          simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil, members, List.cons_append, List.nil_append]
          omega
      · have h3 : t.1 = q := by omega
        obtain ⟨v1, c1⟩ := seg (L := region K (.node a t b))
          (pre := K.blk [t]) (ch := K.lo (contents a))
          (post := K.up (contents a) ++ K.blk (contents b) ++ region K a ++ region K b)
          (o := (K.blk [t]).length)
          (by simp [region, Kids.blk, List.append_assoc]) rfl (K.loE (contents a)) id
          (hK.loValid _)
        obtain ⟨v3, c3⟩ := seg (L := region K (.node a t b))
          (pre := K.blk [t] ++ K.blk (contents a) ++ K.lo (contents b)) (ch := K.up (contents b))
          (post := region K a ++ region K b)
          (o := (K.blk [t] ++ K.blk (contents a) ++ K.lo (contents b)).length)
          (by simp [region, Kids.blk, List.append_assoc]) rfl (K.upE (contents b)) id
          (hK.upValid _)
        rw [route_node_eq h3]
        simp only [emitRoute, if_neg h1, if_neg h2]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · exact v1 x hx
          · exact v3 x hx
        · rw [cnt_append, c1, c3, hK.loCnt, hK.upCnt]
          simp [members]

theorem emitRoute_length (K : Kids) (q : ℕ) (tr : Tree) :
    (emitRoute K q tr).length =
      ((route q tr).lower.map fun t => (K.loE (members t)).length).sum +
      ((route q tr).upper.map fun t => (K.upE (members t)).length).sum := by
  induction tr with
  | empty => simp [emitRoute, route]
  | node a t b iha ihb =>
    by_cases h1 : q < t.1
    · rw [route_node_lt h1]
      simp only [emitRoute, if_pos h1, shiftBy, List.length_append, List.length_map, iha,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, members]
      omega
    · by_cases h2 : t.1 < q
      · rw [route_node_gt h2]
        simp only [emitRoute, if_neg h1, if_pos h2, shiftBy, List.length_append, List.length_map,
          ihb, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, members, List.cons_append, List.nil_append]
        omega
      · rw [route_node_eq (by omega)]
        simp [emitRoute, if_neg h1, if_neg h2, shiftBy, members]

end DynApproxIdx.Main.StaticErrataOracleIndex.S2

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting WeightedGroups PairedStaticRectangles

theorem shiftBy_zero (rs : List Interval) : shiftBy 0 rs = rs := by
  simp [shiftBy]

theorem seg0 {ch post L : List ℕ} (hL : L = ch ++ post) (rs : List Interval) (id : ℕ)
    (hv : ∀ x ∈ rs, x.1 ≤ x.2 ∧ x.2 < ch.length) :
    (∀ x ∈ rs, x.1 ≤ x.2 ∧ x.2 < L.length) ∧ cnt rs L id = cnt rs ch id := by
  have h := seg (pre := ([] : List ℕ)) (ch := ch) (post := post) (L := L) (o := 0)
    (by simpa using hL) rfl rs id hv
  rw [shiftBy_zero] at h
  exact h

theorem shiftBy_length (o : ℕ) (rs : List Interval) : (shiftBy o rs).length = rs.length := by
  simp [shiftBy]

theorem cnt_flatMap {α : Type} (vs : List α) (f : α → List Interval) (L : List ℕ) (id : ℕ) :
    cnt (vs.flatMap f) L id = (vs.map fun v => cnt (f v) L id).sum := by
  induction vs with
  | nil => simp [cnt, selected_nil]
  | cons v vs ih =>
    rw [List.flatMap_cons, cnt_append, ih, List.map_cons, List.sum_cons]

theorem region_congr (K K' : Kids) (hlo : K.lo = K'.lo) (hup : K.up = K'.up) (tr : Tree) :
    region K tr = region K' tr := by
  induction tr with
  | empty => rfl
  | node a t b iha ihb =>
    simp only [region, Kids.blk, hlo, hup, iha, ihb]

theorem tally_one (id : ℕ) (xs : List Entry) :
    tally id (fun _ => 1) xs = (terminalRanks (xs.map Prod.fst) id).length := by
  induction xs with
  | nil => simp [tally, terminalRanks]
  | cons x xs ih =>
    have h : tally id (fun _ => 1) (x :: xs) =
        (if x.1 = id then 1 else 0) + tally id (fun _ => 1) xs := by
      simp [tally]
    rw [h, ih, List.map_cons]
    have e : x.1 :: xs.map Prod.fst = [x.1] ++ xs.map Prod.fst := rfl
    rw [e, terminalRanks_append, List.length_append, List.length_map]
    by_cases hx : x.1 = id
    · simp [terminalRanks, hx]
    · simp [terminalRanks, hx]

theorem flat_sum (ps : List Piece) (vs : List Word) (f : Piece → List Entry) (F : State → ℕ) :
    ((ps.flatMap fun t => vs.map fun v => (v, f t)).map F).sum =
      (ps.map fun t => (vs.map fun v => F (v, f t)).sum).sum := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.sum_cons, Function.comp_def, ih]

theorem children_sumF (edit : Bool) (r p : Word) (bs : List Bucket) (g : Route)
    (F : State → ℕ) :
    ((children edit r p bs g).map F).sum =
      (g.lower.map fun t => F (p, expand edit r (grouped bs (members t)))).sum +
      (g.upper.map fun t => if lcp r p = p.length then 0 else
        ((pc edit r p).map fun v => F (v, grouped bs (members t))).sum).sum := by
  unfold children
  rw [List.map_append, List.sum_append]
  congr 1
  · simp [List.map_map, Function.comp_def]
  · by_cases he : lcp r p = p.length
    · simp [he]
    · simp only [if_neg he]
      exact flat_sum g.upper (pc edit r p) (fun t => grouped bs (members t)) F

theorem children_sum (edit : Bool) (k id : ℕ) (r p : Word) (bs : List Bucket) (g : Route) :
    ((children edit r p bs g).map fun z => search edit id k z.1 z.2).sum =
      (g.lower.map fun t => loCount edit k id r p bs (members t)).sum +
      (g.upper.map fun t => upCount edit k id r p bs (members t)).sum :=
  children_sumF edit r p bs g (fun z => search edit id k z.1 z.2)

theorem search_succ (edit : Bool) (k id : ℕ) (p : Word) (xs : List Entry) :
    search edit id (k + 1) p xs =
      direct edit k id (MajorityReference.heavy (xs.map Prod.snd)) p
          (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)
          (ErrataBuckets.splitAt
            (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)
            (lcp (MajorityReference.heavy (xs.map Prod.snd)) p)) +
      ((ErrataBuckets.splitAt
          (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)
          (lcp (MajorityReference.heavy (xs.map Prod.snd)) p)).lower.map
        fun t => loCount edit k id (MajorityReference.heavy (xs.map Prod.snd)) p
          (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)
          (members t)).sum +
      ((ErrataBuckets.splitAt
          (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)
          (lcp (MajorityReference.heavy (xs.map Prod.snd)) p)).upper.map
        fun t => upCount edit k id (MajorityReference.heavy (xs.map Prod.snd)) p
          (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs)
          (members t)).sum := by
  simp only [search]
  rw [children_sum]
  omega

end DynApproxIdx.Main.StaticErrataOracleIndex.S2

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting WeightedGroups
  PairedStaticRectangles StaticRank

private theorem perm_tally' {a b : List Entry} (h : a.Perm b) (id : ℕ) (f : Word → ℕ) :
    tally id f a = tally id f b := by
  unfold tally
  exact (h.map _).sum_eq

theorem terminal_length (tag : Entry → ℕ) (db : List Entry) :
    (terminal (bins tag db)).length = db.length := by
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega)
      (by simp [cmp]; intros; omega) db
    simpa only [cmp, decide_eq_true_eq] using h
  have h : (bins tag db).flatMap Prod.snd = db.mergeSort cmp ∧ good tag (bins tag db) :=
    gather_spec tag _ sort
  unfold terminal
  rw [List.length_map, h.1, (List.mergeSort_perm db cmp).length_eq]

theorem intervals_valid (s n : ℕ) :
    ∀ x ∈ intervals s (n - s), x.1 ≤ x.2 ∧ x.2 < n := by
  intro x hx
  unfold intervals at hx
  by_cases hc : n - s = 0
  · simp [hc] at hx
  · rw [if_neg hc] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    show s ≤ s + (n - s) - 1 ∧ s + (n - s) - 1 < n
    omega

theorem step_core (buckets : BucketLaw) (edit : Bool) (H : Hooks)
    (k : ℕ) (prevL : List Entry → List ℕ) (prevE : Word → List Entry → List Interval)
    (ih : ∀ (p : Word) (xs : List Entry),
      (∀ q ∈ prevE p xs, q.1 ≤ q.2 ∧ q.2 < (prevL xs).length) ∧
      ∀ id, cnt (prevE p xs) (prevL xs) id = search edit id k p xs)
    (p : Word) (xs : List Entry) (r : Word) (bs : List Bucket)
    (hbs : bs = bins (fun x => lcp r x.2) xs)
    (hE : (∀ q ∈ H.eqEmit k r p xs, q.1 ≤ q.2 ∧ q.2 < (H.eqLab k r xs).length) ∧
      ∀ id, cnt (H.eqEmit k r p xs) (H.eqLab k r xs) id =
        tally id (atQuery edit k r p)
          ((route (lcp r p) (routeTree bs)).equal.toList.flatMap fun i => contentsOf bs i.1))
    (hS : ∀ id, search edit id (k + 1) p xs =
      direct edit k id r p bs (route (lcp r p) (routeTree bs)) +
      ((route (lcp r p) (routeTree bs)).lower.map
        fun t => loCount edit k id r p bs (members t)).sum +
      ((route (lcp r p) (routeTree bs)).upper.map
        fun t => upCount edit k id r p bs (members t)).sum) :
    (∀ q ∈ emitCore edit H prevL prevE k p xs r bs,
        q.1 ≤ q.2 ∧ q.2 < (labelsCore edit H prevL k xs r bs).length) ∧
    ∀ id, cnt (emitCore edit H prevL prevE k p xs r bs) (labelsCore edit H prevL k xs r bs) id =
      search edit id (k + 1) p xs := by
  obtain ⟨K, hKdef⟩ : ∃ K, K = kidsOf edit prevL prevE r p bs := ⟨_, rfl⟩
  have hKlo : ∀ ys, K.lo ys = prevL (expand edit r (grouped bs ys)) := by
    intro ys; rw [hKdef]; rfl
  have hKup : ∀ ys, K.up ys = prevL (grouped bs ys) := by
    intro ys; rw [hKdef]; rfl
  have hKloE : ∀ ys, K.loE ys = prevE p (expand edit r (grouped bs ys)) := by
    intro ys; rw [hKdef]; rfl
  have hKupE : ∀ ys, K.upE ys = if lcp r p = p.length then []
      else (pc edit r p).flatMap fun v => prevE v (grouped bs ys) := by
    intro ys; rw [hKdef]; rfl
  have hreg : region (kidsOf edit prevL (fun _ _ => []) r [] bs) (routeTree bs) =
      region K (routeTree bs) :=
    region_congr _ _ (by rw [hKdef]; rfl) (by rw [hKdef]; rfl) _
  have hlab : labelsCore edit H prevL k xs r bs =
      terminal bs ++ H.eqLab k r xs ++ region K (routeTree bs) := by
    unfold labelsCore
    rw [hreg]
  have hemit : emitCore edit H prevL prevE k p xs r bs =
      (if lcp r p = p.length then
        intervals ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count)
          (xs.length - ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count))
      else []) ++
      shiftBy (terminal bs).length (H.eqEmit k r p xs) ++
      shiftBy (terminal bs ++ H.eqLab k r xs).length
        (emitRoute K (lcp r p) (routeTree bs)) := by
    unfold emitCore
    rw [hKdef]

  have hK : ∀ id, KidsSpec K id (loCount edit k id r p bs) (upCount edit k id r p bs) := by
    intro id
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ys q hq
      rw [hKloE] at hq
      rw [hKlo]
      exact (ih p (expand edit r (grouped bs ys))).1 q hq
    · intro ys q hq
      rw [hKupE] at hq
      rw [hKup]
      by_cases hc : lcp r p = p.length
      · rw [if_pos hc] at hq
        simp at hq
      · rw [if_neg hc] at hq
        obtain ⟨v, _, hq'⟩ := List.mem_flatMap.mp hq
        exact (ih v (grouped bs ys)).1 q hq'
    · intro ys
      rw [hKloE, hKlo]
      exact (ih p (expand edit r (grouped bs ys))).2 id
    · intro ys
      rw [hKupE, hKup]
      by_cases hc : lcp r p = p.length
      · rw [if_pos hc]
        simp [upCount, hc, cnt, selected_nil]
      · rw [if_neg hc, cnt_flatMap]
        simp only [upCount, if_neg hc]
        congr 1
        apply List.map_congr_left
        intro v _
        exact (ih v (grouped bs ys)).2 id

  have hv := fun id => emitRoute_spec K id _ _ (hK id) (lcp r p) (routeTree bs)

  obtain ⟨_, _, hup, _, _⟩ := buckets (fun x => lcp r x.2) xs (lcp r p)
  rw [← hbs] at hup
  obtain ⟨_, l, m, u, _, _, hu, _, hupsel⟩ := direct_rank (fun x => lcp r x.2) xs (lcp r p)
  rw [← hbs] at hupsel
  have hlen : (terminal bs).length = xs.length := by
    rw [hbs]
    exact terminal_length _ xs

  have hd : ∀ id,
      (∀ x ∈ (if lcp r p = p.length then
          intervals ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count)
            (xs.length - ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count))
        else []), x.1 ≤ x.2 ∧ x.2 < (terminal bs).length) ∧
      cnt (if lcp r p = p.length then
          intervals ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count)
            (xs.length - ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count))
        else []) (terminal bs) id =
      if lcp r p = p.length then
        tally id (fun _ => 1)
          ((route (lcp r p) (routeTree bs)).upper.flatMap fun t => grouped bs (members t))
      else 0 := by
    intro id
    by_cases hc : lcp r p = p.length
    · simp only [if_pos hc]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [hlen]
        exact intervals_valid _ _ x hx
      · unfold cnt
        rw [hupsel id, List.length_map, ← tally_one]
        apply perm_tally'
        exact hu.trans hup.symm
    · simp only [if_neg hc]
      refine ⟨by simp, ?_⟩
      simp [cnt, selected_nil]

  rw [hlab, hemit]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact (seg0 (L := terminal bs ++ H.eqLab k r xs ++ region K (routeTree bs))
        (ch := terminal bs) (post := H.eqLab k r xs ++ region K (routeTree bs))
        (by simp [List.append_assoc]) _ 0 (hd 0).1).1 x hx
    · exact (seg (L := terminal bs ++ H.eqLab k r xs ++ region K (routeTree bs))
        (pre := terminal bs) (ch := H.eqLab k r xs) (post := region K (routeTree bs))
        (o := (terminal bs).length) rfl rfl _ 0 hE.1).1 x hx
    · exact (seg (L := terminal bs ++ H.eqLab k r xs ++ region K (routeTree bs))
        (pre := terminal bs ++ H.eqLab k r xs) (ch := region K (routeTree bs))
        (post := ([] : List ℕ)) (o := (terminal bs ++ H.eqLab k r xs).length)
        (by simp) rfl _ 0 (hv 0).1).1 x hx
  · intro id
    rw [cnt_append, cnt_append]
    have c1 := (seg0 (L := terminal bs ++ H.eqLab k r xs ++ region K (routeTree bs))
        (ch := terminal bs) (post := H.eqLab k r xs ++ region K (routeTree bs))
        (by simp [List.append_assoc]) _ id (hd id).1).2
    have c2 := (seg (L := terminal bs ++ H.eqLab k r xs ++ region K (routeTree bs))
        (pre := terminal bs) (ch := H.eqLab k r xs) (post := region K (routeTree bs))
        (o := (terminal bs).length) rfl rfl _ id hE.1).2
    have c3 := (seg (L := terminal bs ++ H.eqLab k r xs ++ region K (routeTree bs))
        (pre := terminal bs ++ H.eqLab k r xs) (ch := region K (routeTree bs))
        (post := ([] : List ℕ)) (o := (terminal bs ++ H.eqLab k r xs).length)
        (by simp) rfl _ id (hv id).1).2
    rw [c1, c2, c3, (hd id).2, hE.2 id, (hv id).2, hS id]
    simp only [direct]
    omega

theorem emitK_spec (buckets : BucketLaw) (edit : Bool) (H : Hooks)
    (hz : ZeroSpec edit H) (he : EqualDepthSpec edit H) :
    ∀ (k : ℕ) (p : Word) (xs : List Entry),
      (∀ q ∈ emitK edit H k p xs, q.1 ≤ q.2 ∧ q.2 < (labelsK edit H k xs).length) ∧
      ∀ id, cnt (emitK edit H k p xs) (labelsK edit H k xs) id = search edit id k p xs := by
  intro k
  induction k with
  | zero =>
    intro p xs
    exact ⟨(hz p xs).1, fun id => (hz p xs).2 id⟩
  | succ k ih =>
    intro p xs
    exact step_core buckets edit H k (labelsK edit H k) (emitK edit H k) ih p xs
      (MajorityReference.heavy (xs.map Prod.snd))
      (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs) rfl
      (he k p xs) (fun id => search_succ edit k id p xs)

theorem step_length (edit : Bool) (H : Hooks) (Ceq : ℕ)
    (hel : ∀ k p xs, (H.eqEmit k (MajorityReference.heavy (xs.map Prod.snd)) p xs).length ≤ Ceq)
    (k : ℕ) (prevL : List Entry → List ℕ) (prevE : Word → List Entry → List Interval)
    (W : Word → List Entry → ℕ) (ih : ∀ p xs, (prevE p xs).length ≤ W p xs)
    (p : Word) (xs : List Entry) (r : Word) (bs : List Bucket)
    (hr : r = MajorityReference.heavy (xs.map Prod.snd)) :
    (emitCore edit H prevL prevE k p xs r bs).length ≤
      (1 + Ceq) + ((children edit r p bs (ErrataBuckets.splitAt bs (lcp r p))).map
        fun z => W z.1 z.2).sum := by
  have hhd : (if lcp r p = p.length then
      intervals ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count)
        (xs.length - ((seek (lcp r p) (index bs)).start + (seek (lcp r p) (index bs)).count))
      else []).length ≤ 1 := by
    split
    · unfold intervals
      split <;> simp
    · simp
  have heq := hel k p xs
  rw [← hr] at heq
  have hroute := emitRoute_length (kidsOf edit prevL prevE r p bs) (lcp r p) (routeTree bs)
  rw [children_sumF]
  try dsimp only
  unfold emitCore
  simp only [List.length_append, shiftBy_length]
  have hsplit : ErrataBuckets.splitAt bs (lcp r p) = route (lcp r p) (routeTree bs) := rfl
  rw [hsplit]

  have lo : ((route (lcp r p) (routeTree bs)).lower.map fun t =>
        ((kidsOf edit prevL prevE r p bs).loE (members t)).length).sum ≤
      ((route (lcp r p) (routeTree bs)).lower.map fun t =>
        W p (expand edit r (grouped bs (members t)))).sum := by
    apply List.sum_le_sum
    intro t _
    exact ih p _
  have up : ((route (lcp r p) (routeTree bs)).upper.map fun t =>
        ((kidsOf edit prevL prevE r p bs).upE (members t)).length).sum ≤
      ((route (lcp r p) (routeTree bs)).upper.map fun t =>
        if lcp r p = p.length then 0 else
          ((pc edit r p).map fun v => W v (grouped bs (members t))).sum).sum := by
    apply List.sum_le_sum
    intro t _
    by_cases hc : lcp r p = p.length
    · simp [kidsOf, hc]
    · simp only [kidsOf, if_neg hc, List.length_flatMap]
      apply List.sum_le_sum
      intro v _
      exact ih v _
  omega

theorem emitK_length (edit : Bool) (H : Hooks) (Ceq Cz : ℕ)
    (hzl : ∀ p xs, (H.zeroEmit p xs).length ≤ Cz)
    (hel : ∀ k p xs, (H.eqEmit k (MajorityReference.heavy (xs.map Prod.snd)) p xs).length ≤ Ceq) :
    ∀ (k : ℕ) (p : Word) (xs : List Entry),
      (emitK edit H k p xs).length ≤ emitWork edit Ceq Cz k p xs := by
  intro k
  induction k with
  | zero => intro p xs; exact hzl p xs
  | succ k ih =>
    intro p xs
    have h := step_length edit H Ceq hel k (labelsK edit H k) (emitK edit H k)
      (fun p xs => emitWork edit Ceq Cz k p xs) ih p xs _
      (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs) rfl
    simpa only [emitK, emitWork] using h

end DynApproxIdx.Main.StaticErrataOracleIndex.S2

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataDivergence

theorem lexLe_total : ∀ s t : Word, lexLe s t = true ∨ lexLe t s = true
  | [], t => by simp [lexLe]
  | a :: s, [] => by simp [lexLe]
  | a :: s, b :: t => by
    by_cases h1 : a < b
    · left; simp [lexLe, h1]
    · by_cases h2 : a = b
      · subst h2
        rcases lexLe_total s t with h | h
        · left; simpa [lexLe] using h
        · right; simpa [lexLe] using h
      · right
        have h3 : b < a := by omega
        simp [lexLe, h3]

theorem lexLe_trans : ∀ s t u : Word, lexLe s t = true → lexLe t u = true → lexLe s u = true
  | [], _, _, _, _ => by simp [lexLe]
  | a :: s, [], _, h, _ => by simp [lexLe] at h
  | a :: s, b :: t, [], _, h => by simp [lexLe] at h
  | a :: s, b :: t, c :: u, h1, h2 => by
    simp only [lexLe] at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have : a < c := by omega
        simp [this]
      · by_cases hbc' : b = c
        · subst hbc'
          simp [hab]
        · simp [hbc, hbc'] at h2
    · by_cases hab' : a = b
      · subst hab'
        by_cases hbc : a < c
        · simp [hbc]
        · by_cases hbc' : a = c
          · subst hbc'
            simp at h1 h2 ⊢
            exact lexLe_trans s t u h1 h2
          · simp [hbc, hbc'] at h2
      · simp [hab, hab'] at h1

theorem lexLe_refl : ∀ s : Word, lexLe s s = true
  | [] => by simp [lexLe]
  | a :: s => by simpa [lexLe] using lexLe_refl s

theorem lexLe_antisymm : ∀ s t : Word, lexLe s t = true → lexLe t s = true → s = t
  | [], [], _, _ => rfl
  | [], b :: t, _, h => by simp [lexLe] at h
  | a :: s, [], h, _ => by simp [lexLe] at h
  | a :: s, b :: t, h1, h2 => by
    simp only [lexLe] at h1 h2
    by_cases hab : a < b
    · have hn : ¬ b < a := by omega
      have hn' : ¬ b = a := by omega
      simp [hn, hn'] at h2
    · by_cases hab' : a = b
      · subst hab'
        simp at h1 h2
        rw [lexLe_antisymm s t h1 h2]
      · simp [hab, hab'] at h1

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataDivergence

theorem lexLe_iff_lcp : ∀ s t : Word, lexLe s t = true ↔
    (lcp s t = s.length ∨ ∃ a b, (s.drop (lcp s t)).head? = some a ∧
      (t.drop (lcp s t)).head? = some b ∧ a < b)
  | [], t => by simp [lexLe, lcp]
  | a :: s, [] => by simp [lexLe, lcp]
  | a :: s, b :: t => by
    by_cases hab : a = b
    · subst hab
      have e : lcp (a :: s) (a :: t) = lcp s t + 1 := by
        rw [lcp, if_pos rfl]; omega
      rw [e]
      simpa [lexLe] using lexLe_iff_lcp s t
    · have e : lcp (a :: s) (b :: t) = 0 := by simp [lcp, hab]
      rw [e]
      by_cases hlt : a < b
      · constructor
        · intro _
          exact Or.inr ⟨a, b, rfl, rfl, hlt⟩
        · intro _
          simp [lexLe, hlt]
      · have hba : b < a := by omega
        constructor
        · intro h
          simp [lexLe, hlt, hab] at h
        · intro h
          rcases h with h | ⟨x, y, hx, hy, hxy⟩
          · simp at h
          · simp at hx hy
            omega

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.S2

theorem cls_le_two (p s : Word) : cls p s ≤ 2 := by
  unfold cls
  split_ifs <;> omega

theorem cls_nil (s : Word) : cls [] s = 1 := by simp [cls, isPre]

theorem cls_cons_nil (a : ℕ) (p : Word) : cls (a :: p) [] = 0 := by simp [cls, isPre, lexLe]

theorem cls_cons_cons_lt {a b : ℕ} (h : b < a) (p s : Word) : cls (a :: p) (b :: s) = 0 := by
  have hne : a ≠ b := by omega
  simp [cls, isPre, lexLe, h, hne]

theorem cls_cons_cons_gt {a b : ℕ} (h : a < b) (p s : Word) : cls (a :: p) (b :: s) = 2 := by
  have hne : a ≠ b := by omega
  have hn : ¬ b < a := by omega
  have hne' : ¬ b = a := by omega
  simp [cls, isPre, lexLe, hne, hn, hne']

theorem cls_cons_cons_eq (a : ℕ) (p s : Word) : cls (a :: p) (a :: s) = cls p s := by
  simp [cls, isPre, lexLe]

theorem cls_mono : ∀ (p s t : Word), lexLe s t = true → cls p s ≤ cls p t
  | [], s, t, _ => by simp [cls_nil]
  | a :: p, [], t, _ => by simp [cls_cons_nil]
  | a :: p, b :: s, [], h => by simp [lexLe] at h
  | a :: p, b :: s, c :: t, h => by
    simp only [lexLe] at h
    by_cases hbc : b < c
    · rcases lt_trichotomy b a with hba | hba | hba
      · have e1 := cls_cons_cons_lt hba p s
        omega
      · have e2 : cls (a :: p) (c :: t) = 2 := cls_cons_cons_gt (by omega) p t
        have e3 := cls_le_two (a :: p) (b :: s)
        omega
      · have e1 := cls_cons_cons_gt hba p s
        have e2 : cls (a :: p) (c :: t) = 2 := cls_cons_cons_gt (by omega) p t
        omega
    · by_cases hbc' : b = c
      · have h' : lexLe s t = true := by
          subst hbc'
          simpa [hbc] using h
        rcases lt_trichotomy b a with hba | hba | hba
        · have e1 := cls_cons_cons_lt hba p s
          have e2 : cls (a :: p) (c :: t) = 0 := cls_cons_cons_lt (by omega) p t
          omega
        · have e1 : cls (a :: p) (b :: s) = cls p s := by
            rw [← hba]; exact cls_cons_cons_eq b p s
          have e2 : cls (a :: p) (c :: t) = cls p t := by
            rw [← hba, ← hbc']; exact cls_cons_cons_eq b p t
          have := cls_mono p s t h'
          omega
        · have e1 := cls_cons_cons_gt hba p s
          have e2 : cls (a :: p) (c :: t) = 2 := cls_cons_cons_gt (by omega) p t
          omega
      · simp [hbc, hbc'] at h

theorem cls_eq_one_iff (p s : Word) : cls p s = 1 ↔ isPre p s = true := by
  unfold cls
  split_ifs with h1 h2 <;> simp_all

theorem split3 (f : Entry → ℕ) (hf : ∀ x, f x ≤ 2) :
    ∀ L : List Entry, L.Pairwise (fun x y => f x ≤ f y) →
      L = fBlk f 0 L ++ fBlk f 1 L ++ fBlk f 2 L
  | [], _ => rfl
  | x :: L, h => by
    have hp := List.pairwise_cons.mp h
    have ih := split3 f hf L hp.2
    have h2 := hf x
    unfold fBlk at ih ⊢
    by_cases h0 : f x = 0
    · have e0 : (x :: L).filter (fun e => decide (f e = 0)) =
          x :: L.filter (fun e => decide (f e = 0)) :=
        List.filter_cons_of_pos (by simp [h0])
      have e1 : (x :: L).filter (fun e => decide (f e = 1)) =
          L.filter (fun e => decide (f e = 1)) :=
        List.filter_cons_of_neg (by simp [h0])
      have e2 : (x :: L).filter (fun e => decide (f e = 2)) =
          L.filter (fun e => decide (f e = 2)) :=
        List.filter_cons_of_neg (by simp [h0])
      rw [e0, e1, e2, List.cons_append, List.cons_append]
      exact congrArg (x :: ·) ih
    · by_cases h1 : f x = 1
      · have hnil : L.filter (fun e => decide (f e = 0)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have := hp.1 y hy
          simp only [decide_eq_true_eq]
          omega
        have e0 : (x :: L).filter (fun e => decide (f e = 0)) =
            L.filter (fun e => decide (f e = 0)) :=
          List.filter_cons_of_neg (by simp [h0])
        have e1 : (x :: L).filter (fun e => decide (f e = 1)) =
            x :: L.filter (fun e => decide (f e = 1)) :=
          List.filter_cons_of_pos (by simp [h1])
        have e2 : (x :: L).filter (fun e => decide (f e = 2)) =
            L.filter (fun e => decide (f e = 2)) :=
          List.filter_cons_of_neg (by simp [h1])
        rw [e0, e1, e2, hnil]
        rw [hnil] at ih
        simp only [List.nil_append, List.cons_append] at ih ⊢
        exact congrArg (x :: ·) ih
      · have h2' : f x = 2 := by omega
        have hnil0 : L.filter (fun e => decide (f e = 0)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have := hp.1 y hy
          have := hf y
          simp only [decide_eq_true_eq]
          omega
        have hnil1 : L.filter (fun e => decide (f e = 1)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have := hp.1 y hy
          have := hf y
          simp only [decide_eq_true_eq]
          omega
        have e0 : (x :: L).filter (fun e => decide (f e = 0)) =
            L.filter (fun e => decide (f e = 0)) :=
          List.filter_cons_of_neg (by simp [h0])
        have e1 : (x :: L).filter (fun e => decide (f e = 1)) =
            L.filter (fun e => decide (f e = 1)) :=
          List.filter_cons_of_neg (by simp [h1])
        have e2 : (x :: L).filter (fun e => decide (f e = 2)) =
            x :: L.filter (fun e => decide (f e = 2)) :=
          List.filter_cons_of_pos (by simp [h2'])
        rw [e0, e1, e2, hnil0, hnil1]
        rw [hnil0, hnil1] at ih
        simp only [List.nil_append] at ih ⊢
        exact congrArg (x :: ·) ih

theorem split3_cls (p : Word) (L : List Entry)
    (h : L.Pairwise (fun x y => cls p x.2 ≤ cls p y.2)) :
    L = clsBlk p 0 L ++ clsBlk p 1 L ++ clsBlk p 2 L :=
  split3 (fun e => cls p e.2) (fun e => cls_le_two p e.2) L h

theorem tally_app (id : ℕ) (f : Word → ℕ) (a b : List Entry) :
    tally id f (a ++ b) = tally id f a + tally id f b := by simp [tally]

theorem tally_cong (id : ℕ) {f g : Word → ℕ} (ys : List Entry)
    (h : ∀ e ∈ ys, f e.2 = g e.2) : tally id f ys = tally id g ys := by
  unfold tally
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [h e he]

theorem tally_zero' (id : ℕ) (ys : List Entry) : tally id (fun _ => 0) ys = 0 := by
  induction ys with
  | nil => rfl
  | cons e ys ih => simpa [tally] using ih

theorem tally_perm' {a b : List Entry} (h : a.Perm b) (id : ℕ) (f : Word → ℕ) :
    tally id f a = tally id f b := by
  unfold tally
  exact (h.map _).sum_eq

theorem strip_isEmpty (p s : Word) : (strip p s).1.isEmpty = isPre p s := by
  induction p generalizing s with
  | nil => cases s <;> simp [strip, isPre]
  | cons a p ih =>
    cases s with
    | nil => simp [strip, isPre]
    | cons b s =>
      by_cases h : a = b
      · subst h
        simp [strip, isPre, ih]
      · simp [strip, isPre, h]

theorem hits_zero (p : Word) : ∀ s : Word,
    HammingDispatch.hits 0 p s = if isPre p s = true then 1 else 0 := by
  induction p with
  | nil => intro s; simp [HammingDispatch.hits, isPre]
  | cons a p ih =>
    intro s
    cases s with
    | nil => simp [HammingDispatch.hits, isPre]
    | cons b s =>
      by_cases h : a = b
      · subst h
        simp [HammingDispatch.hits, isPre, ih]
      · simp [HammingDispatch.hits, isPre, h]

theorem score_zero (edit : Bool) (p s : Word) :
    score edit 0 p s = if isPre p s = true then 1 else 0 := by
  cases edit
  · simp [score, hits_zero]
  · simp [score, GreedyPrefix.reports, strip_isEmpty]

theorem sortRows_pairwise (xs : List Entry) :
    (sortRows xs).Pairwise (fun a b => lexLe a.2 b.2 = true) :=
  List.pairwise_mergeSort (le := fun a b : Entry => lexLe a.2 b.2)
    (fun a b c h1 h2 => lexLe_trans _ _ _ h1 h2)
    (fun a b => Bool.or_eq_true_iff.mpr (lexLe_total a.2 b.2))
    xs

theorem sortRows_perm (xs : List Entry) : (sortRows xs).Perm xs :=
  List.mergeSort_perm xs _

theorem intervals_inside (s c n : ℕ) (h : s + c ≤ n) :
    ∀ x ∈ intervals s c, x.1 ≤ x.2 ∧ x.2 < n := by
  intro x hx
  unfold intervals at hx
  by_cases hc : c = 0
  · simp [hc] at hx
  · rw [if_neg hc] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    show s ≤ s + c - 1 ∧ s + c - 1 < n
    omega

theorem zero_core (edit : Bool) (p : Word) (xs L : List Entry)
    (hperm : L.Perm xs) (hL : L.Pairwise (fun x y => cls p x.2 ≤ cls p y.2)) (id : ℕ) :
    (∀ q ∈ intervals (clsBlk p 0 L).length (clsBlk p 1 L).length,
        q.1 ≤ q.2 ∧ q.2 < (L.map Prod.fst).length) ∧
    cnt (intervals (clsBlk p 0 L).length (clsBlk p 1 L).length) (L.map Prod.fst) id =
      tally id (score edit 0 p) xs := by
  have hs := split3_cls p L hL
  have hlen : L.length = (clsBlk p 0 L).length + (clsBlk p 1 L).length +
      (clsBlk p 2 L).length := by
    conv_lhs => rw [hs]
    simp [List.length_append, Nat.add_assoc]
  have hmap : L.map Prod.fst = (clsBlk p 0 L).map Prod.fst ++ (clsBlk p 1 L).map Prod.fst ++
      (clsBlk p 2 L).map Prod.fst := by
    conv_lhs => rw [hs]
    simp [List.map_append]
  refine ⟨?_, ?_⟩
  · apply intervals_inside
    rw [List.length_map]
    omega
  · rw [hmap]
    unfold cnt
    have hsl := slice ((clsBlk p 0 L).map Prod.fst) ((clsBlk p 1 L).map Prod.fst)
      ((clsBlk p 2 L).map Prod.fst) id
    simp only [List.length_map] at hsl
    rw [hsl, List.length_map, ← tally_one]

    rw [← tally_perm' hperm]
    have e : tally id (score edit 0 p) L = tally id (score edit 0 p) (clsBlk p 0 L) +
        tally id (score edit 0 p) (clsBlk p 1 L) + tally id (score edit 0 p) (clsBlk p 2 L) := by
      conv_lhs => rw [hs]
      rw [tally_app, tally_app]
    rw [e]
    have z0 : tally id (score edit 0 p) (clsBlk p 0 L) = 0 := by
      rw [tally_cong id _ (g := fun _ => 0)]
      · exact tally_zero' id _
      · intro x hx
        unfold clsBlk fBlk at hx
        have hc := (List.mem_filter.mp hx).2
        simp only [decide_eq_true_eq] at hc
        rw [score_zero]
        have : ¬ isPre p x.2 = true := fun h => by
          have := (cls_eq_one_iff p x.2).mpr h
          omega
        simp [this]
    have z2 : tally id (score edit 0 p) (clsBlk p 2 L) = 0 := by
      rw [tally_cong id _ (g := fun _ => 0)]
      · exact tally_zero' id _
      · intro x hx
        unfold clsBlk fBlk at hx
        have hc := (List.mem_filter.mp hx).2
        simp only [decide_eq_true_eq] at hc
        rw [score_zero]
        have : ¬ isPre p x.2 = true := fun h => by
          have := (cls_eq_one_iff p x.2).mpr h
          omega
        simp [this]
    have z1 : tally id (score edit 0 p) (clsBlk p 1 L) = tally id (fun _ => 1) (clsBlk p 1 L) := by
      apply tally_cong
      intro x hx
      unfold clsBlk fBlk at hx
      have hc := (List.mem_filter.mp hx).2
      simp only [decide_eq_true_eq] at hc
      rw [score_zero]
      have : isPre p x.2 = true := (cls_eq_one_iff p x.2).mp hc
      simp [this]
    rw [z0, z1, z2]
    omega

theorem zeroSpecD (edit : Bool) (p : Word) (xs : List Entry) :
    (∀ q ∈ zeroEmitD p xs, q.1 ≤ q.2 ∧ q.2 < (zeroLabD xs).length) ∧
    ∀ id, cnt (zeroEmitD p xs) (zeroLabD xs) id = tally id (score edit 0 p) xs := by
  have hL : (sortRows xs).Pairwise (fun x y => cls p x.2 ≤ cls p y.2) :=
    (sortRows_pairwise xs).imp (fun h => cls_mono p _ _ h)
  exact ⟨(zero_core edit p xs _ (sortRows_perm xs) hL 0).1,
    fun id => (zero_core edit p xs _ (sortRows_perm xs) hL id).2⟩

theorem zeroSpec_of_hooks (edit : Bool) (H : Hooks)
    (hl : H.zeroLab = zeroLabD) (he : H.zeroEmit = zeroEmitD) : ZeroSpec edit H := by
  intro p xs
  rw [hl, he]
  exact zeroSpecD edit p xs

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.S2

theorem slice_blocks (f : Entry → ℕ) (hf : ∀ x, f x ≤ 2) (L : List Entry)
    (hL : L.Pairwise (fun x y => f x ≤ f y)) (id : ℕ) :
    selected (intervals (fBlk f 0 L).length (fBlk f 1 L).length) (terminalRanks (L.map Prod.fst) id) =
      (terminalRanks ((fBlk f 1 L).map Prod.fst) id).map (fun j => (fBlk f 0 L).length + j) := by
  have hs := split3 f hf L hL
  have hmap : L.map Prod.fst = (fBlk f 0 L).map Prod.fst ++ (fBlk f 1 L).map Prod.fst ++
      (fBlk f 2 L).map Prod.fst := by
    conv_lhs => rw [hs]
    simp [List.map_append]
  rw [hmap]
  have h := slice ((fBlk f 0 L).map Prod.fst) ((fBlk f 1 L).map Prod.fst)
    ((fBlk f 2 L).map Prod.fst) id
  simpa only [List.length_map] using h

theorem clsBlk_one_eq_filter (p : Word) (L : List Entry) :
    clsBlk p 1 L = L.filter fun e => isPre p e.2 := by
  unfold clsBlk fBlk
  apply List.filter_congr
  intro e _
  simp [cls_eq_one_iff]

theorem prefix_rows_slice (π : Word) (L : List Entry)
    (hL : L.Pairwise (fun x y => lexLe x.2 y.2 = true)) (id : ℕ) :
    selected (intervals (clsBlk π 0 L).length (clsBlk π 1 L).length)
        (terminalRanks (L.map Prod.fst) id) =
      (terminalRanks ((L.filter fun e => isPre π e.2).map Prod.fst) id).map
        (fun j => (clsBlk π 0 L).length + j) := by
  have h := slice_blocks (fun e => cls π e.2) (fun e => cls_le_two π e.2) L
    (hL.imp (fun h => cls_mono π _ _ h)) id
  rw [← clsBlk_one_eq_filter]
  exact h

theorem eqCls_le_two (π s : Word) : eqCls π s ≤ 2 := by
  unfold eqCls
  split_ifs <;> omega

theorem eqCls_one {π s : Word} (h1 : lexLe s π = true) (h2 : lexLe π s = true) :
    eqCls π s = 1 := by simp [eqCls, h1, h2]

theorem eqCls_zero {π s : Word} (h1 : lexLe s π = true) (h2 : ¬ lexLe π s = true) :
    eqCls π s = 0 := by simp [eqCls, h1, h2]

theorem eqCls_two {π s : Word} (h : ¬ lexLe s π = true) : eqCls π s = 2 := by
  simp [eqCls, h]

theorem eqCls_mono (π s t : Word) (h : lexLe s t = true) : eqCls π s ≤ eqCls π t := by
  by_cases ht : lexLe t π = true
  · have hs := lexLe_trans _ _ _ h ht
    by_cases hps : lexLe π s = true
    · have hpt := lexLe_trans _ _ _ hps h
      have e1 := eqCls_one hs hps
      have e2 := eqCls_one ht hpt
      omega
    · by_cases hpt : lexLe π t = true
      · have e1 := eqCls_zero hs hps
        have e2 := eqCls_one ht hpt
        omega
      · have e1 := eqCls_zero hs hps
        have e2 := eqCls_zero ht hpt
        omega
  · have e := eqCls_two (π := π) (s := t) ht
    have := eqCls_le_two π s
    omega

theorem eqCls_eq_one_iff (π s : Word) : eqCls π s = 1 ↔ s = π := by
  constructor
  · intro h
    by_cases h1 : lexLe s π = true
    · by_cases h2 : lexLe π s = true
      · exact lexLe_antisymm _ _ h1 h2
      · have := eqCls_zero h1 h2
        omega
    · have := eqCls_two h1
      omega
  · rintro rfl
    exact eqCls_one (lexLe_refl _) (lexLe_refl _)

theorem eqBlk_one_eq_filter (π : Word) (L : List Entry) :
    fBlk (fun e => eqCls π e.2) 1 L = L.filter fun e => decide (e.2 = π) := by
  unfold fBlk
  apply List.filter_congr
  intro e _
  simp [eqCls_eq_one_iff]

theorem exact_rows_slice (π : Word) (L : List Entry)
    (hL : L.Pairwise (fun x y => lexLe x.2 y.2 = true)) (id : ℕ) :
    selected (intervals (fBlk (fun e => eqCls π e.2) 0 L).length
        (fBlk (fun e => eqCls π e.2) 1 L).length) (terminalRanks (L.map Prod.fst) id) =
      (terminalRanks ((L.filter fun e => decide (e.2 = π)).map Prod.fst) id).map
        (fun j => (fBlk (fun e => eqCls π e.2) 0 L).length + j) := by
  have h := slice_blocks (fun e => eqCls π e.2) (fun e => eqCls_le_two π e.2) L
    (hL.imp (fun h => eqCls_mono π _ _ h)) id
  rw [← eqBlk_one_eq_filter]
  exact h

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting
open DynApproxIdx.Main.StaticErrataOracleIndex.S2

theorem equalDepthSpec_of_eqLayout (edit : Bool) (H : Hooks) (h : EqLayoutSpec edit H) :
    EqualDepthSpec edit H := by
  intro k p xs
  have h' := h k p xs
  dsimp only at h' ⊢
  refine ⟨h'.1, fun id => ?_⟩
  rw [h'.2 id]
  exact EqualDepth.eqCount_eq edit k id _ _ _

theorem eqLayout_true_of_leaf (H : Hooks) (h : EqLeafSpec H) : EqLayoutSpec true H := by
  intro k p xs
  have h' := h k p xs
  dsimp only at h' ⊢
  refine ⟨h'.1, fun id => ?_⟩
  rw [h'.2 id, EqualDepth.eqCount, if_pos rfl]
  exact (EqualDepth.eqCountE_leaves k id _ _ _).symm

theorem emit_layer (buckets : BucketLaw) (edit : Bool) (H : Hooks)
    (hzl : H.zeroLab = zeroLabD) (hze : H.zeroEmit = zeroEmitD)
    (hq : EqLayoutSpec edit H) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary) :
    LayerOutput edit k r p corpus db (labelsK edit H k (entries corpus db))
      (emitK edit H k p (entries corpus db)) := by
  have hz := zeroSpec_of_hooks edit H hzl hze
  have he := equalDepthSpec_of_eqLayout edit H hq
  have hmain := emitK_spec buckets edit H hz he k p (entries corpus db)
  exact layer_of_search buckets edit k r p corpus db _ _ hmain.1 (fun id => hmain.2 id)

theorem emit_layer_leaf (buckets : BucketLaw) (H : Hooks)
    (hzl : H.zeroLab = zeroLabD) (hze : H.zeroEmit = zeroEmitD)
    (hq : EqLeafSpec H) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary) :
    LayerOutput true k r p corpus db (labelsK true H k (entries corpus db))
      (emitK true H k p (entries corpus db)) :=
  emit_layer buckets true H hzl hze (eqLayout_true_of_leaf H hq) k r p corpus db

theorem emit_layer_length (edit : Bool) (H : Hooks) (Ceq Cz : ℕ)
    (hzl : ∀ p xs, (H.zeroEmit p xs).length ≤ Cz)
    (hel : ∀ k p xs, (H.eqEmit k (MajorityReference.heavy (xs.map Prod.snd)) p xs).length ≤ Ceq)
    (k : ℕ) (p : Word) (corpus : Corpus) (db : Dictionary) :
    (emitK edit H k p (entries corpus db)).length ≤ emitWork edit Ceq Cz k p (entries corpus db) :=
  emitK_length edit H Ceq Cz hzl hel k p _

theorem zeroEmitD_length (p : Word) (xs : List Entry) : (zeroEmitD p xs).length ≤ 1 := by
  unfold zeroEmitD StaticRank.intervals
  split <;> simp

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

theorem layL_nil (L : List ℕ) (n : ℕ) : layL L n [] = [] := by
  induction n with
  | zero => simp [layL, emptyRows]
  | succ n ih => simp [layL, emptyRows, tails, ih]

theorem short_tails {n : ℕ} {ys : List Entry} (h : Short (n+1) ys) (c : ℕ) :
    Short n (tails c ys) := by
  intro e he
  obtain ⟨⟨i, w⟩, hmem, hw⟩ := List.mem_filterMap.mp he
  cases w with
  | nil => simp at hw
  | cons z zs =>
    by_cases hz : z = c
    · have hw' : (i, zs) = e := by simpa [hz] using hw
      subst hw'
      have := h (i, z::zs) hmem
      simpa using this
    · simp [hz] at hw

theorem short_withHead {n : ℕ} {ys : List Entry} (h : Short n ys) (c : ℕ) :
    Short n (withHead c ys) := fun e he => h e (List.mem_of_mem_filter he)

theorem tails_nil_short0 {ys : List Entry} (h : Short 0 ys) (c : ℕ) : tails c ys = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨⟨i, w⟩, hmem, hw⟩ := List.mem_filterMap.mp he
  have hl := h _ hmem
  cases w with
  | nil => simp at hw
  | cons z zs => simp at hl

theorem withHead_nil_short0 {ys : List Entry} (h : Short 0 ys) (c : ℕ) : withHead c ys = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have hm := List.mem_filter.mp he
  have hl := h e hm.1
  have hh := hm.2
  rcases e with ⟨i, w⟩
  cases w with
  | nil => simp at hh
  | cons z zs => simp at hl

theorem emptyRows_short0 {ys : List Entry} (h : Short 0 ys) : emptyRows ys = ys := by
  apply List.filter_eq_self.mpr
  intro e he
  have hl := h e he
  rcases e with ⟨i, w⟩
  cases w with
  | nil => simp
  | cons z zs => simp at hl

theorem tails_nil_of_not_mem {L : List ℕ} {ys : List Entry} (h : Alpha L ys) {x : ℕ}
    (hx : x ∉ L) : tails x ys = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨⟨i, w⟩, hmem, hw⟩ := List.mem_filterMap.mp he
  cases w with
  | nil => simp at hw
  | cons z zs =>
    by_cases hz : z = x
    · have := h (i, z::zs) hmem z (by simp)
      rw [hz] at this
      exact hx this
    · simp [hz] at hw

theorem gr_nil (id : ℕ) (L : List ℕ) (hL : L.Nodup) (k : ℕ) (P : Word) : gr id L k P [] = 0 := by
  rw [gr_exact id L hL k P [] (fun e he => by simp at he)]
  rfl

theorem zeroLevel_nil (id : ℕ) (P : Word) : zeroLevel id P [] = 0 := by
  rw [zero_exact]; rfl

theorem count_map_fst (id : ℕ) (ys : List Entry) :
    (ys.map Prod.fst).count id = tally id (fun _ => 1) ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    rw [List.map_cons, List.count_cons, ih, tally_cons]
    by_cases h : e.1 = id <;> simp [h, Nat.add_comm]

theorem tally_partition (id : ℕ) (L : List ℕ) (hL : L.Nodup) (ys : List Entry) (h : Alpha L ys) :
    tally id (fun _ => 1) ys = tally id (fun _ => 1) (emptyRows ys) +
      (L.map fun c => tally id (fun _ => 1) (tails c ys)).sum := by
  have e1 : (L.map fun c => tally id (fun _ => 1) (tails c ys)).sum =
      tally id (fun w => (L.map fun c => tailFn c (fun _ => 1) w).sum) ys := by
    rw [← sum_tally]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [tally_tails]
  rw [e1, tally_empty, ← tally_add]
  apply tally_congr
  intro e he
  rcases e with ⟨i, w⟩
  cases w with
  | nil => simp [tailFn]
  | cons z zs =>
    have hz : z ∈ L := h (i, z::zs) he z (by simp)
    have := sum_ite_mem L hL z 1
    simp [tailFn, this, hz]

theorem count_layL (id : ℕ) (L : List ℕ) (hL : L.Nodup) :
    ∀ (n : ℕ) (ys : List Entry), Alpha L ys → Short n ys →
      (layL L n ys).count id = tally id (fun _ => 1) ys := by
  intro n
  induction n with
  | zero =>
    intro ys _ hs
    rw [layL, count_map_fst, emptyRows_short0 hs]
  | succ n ih =>
    intro ys hA hs
    rw [layL, List.count_append, List.count_flatMap, count_map_fst, tally_partition id L hL ys hA]
    congr 1
    apply congrArg
    apply List.map_congr_left
    intro c _
    exact ih (tails c ys) (alpha_tails hA c) (short_tails hs c)

theorem starts_fst (L0 : List ℕ) (n : ℕ) (ys : List Entry) :
    ∀ (L : List ℕ) (off : ℕ), (starts L0 n ys L off).map Prod.fst = L := by
  intro L
  induction L with
  | nil => intro off; rfl
  | cons c L ih => intro off; simp [starts, ih]

theorem starts_sum (L0 : List ℕ) (n : ℕ) (ys : List Entry) (V : ℕ → ℕ) :
    ∀ (L : List ℕ) (off : ℕ), ((starts L0 n ys L off).map fun z => V z.1).sum = (L.map V).sum := by
  intro L
  induction L with
  | nil => intro off; rfl
  | cons c L ih => intro off; simp [starts, ih]

theorem starts_mem (L0 : List ℕ) (n : ℕ) (ys : List Entry) :
    ∀ (L : List ℕ) (off : ℕ) (z : ℕ × ℕ), z ∈ starts L0 n ys L off → z.1 ∈ L := by
  intro L
  induction L with
  | nil => intro off z hz; simp [starts] at hz
  | cons c L ih =>
    intro off z hz
    simp only [starts, List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp
    · exact List.mem_cons_of_mem _ (ih _ z hz)

theorem blk_starts (L0 : List ℕ) (n : ℕ) (ys : List Entry) (T : List ℕ) :
    ∀ (L : List ℕ) (off : ℕ) (pre post : List ℕ),
      T = pre ++ L.flatMap (fun c => layL L0 n (tails c ys)) ++ post → pre.length = off →
      ∀ z ∈ starts L0 n ys L off, Blk T z.2 (layL L0 n (tails z.1 ys)) := by
  intro L
  induction L with
  | nil => intro off pre post _ _ z hz; simp [starts] at hz
  | cons c L ih =>
    intro off pre post hT hoff z hz
    simp only [starts, List.mem_cons] at hz
    rcases hz with rfl | hz
    · refine ⟨pre, L.flatMap (fun c => layL L0 n (tails c ys)) ++ post, ?_, hoff⟩
      rw [hT]; simp [List.flatMap_cons, List.append_assoc]
    · refine ih (off + (layL L0 n (tails c ys)).length) (pre ++ layL L0 n (tails c ys)) post ?_ ?_ z hz
      · rw [hT]; simp [List.flatMap_cons, List.append_assoc]
      · simp [hoff]

theorem blk_children (L : List ℕ) (n : ℕ) (ys : List Entry) (T : List ℕ) (s : ℕ)
    (hb : Blk T s (layL L (n+1) ys)) :
    ∀ z ∈ starts L n ys L (s + (emptyRows ys).length),
      Blk T z.2 (layL L n (tails z.1 ys)) ∧ z.1 ∈ L := by
  intro z hz
  refine ⟨?_, starts_mem L n ys L _ z hz⟩
  obtain ⟨pre, post, hT, hs⟩ := hb
  refine blk_starts L n ys T L _ (pre ++ (emptyRows ys).map Prod.fst) post ?_ ?_ z hz
  · rw [hT, layL]; simp [List.append_assoc]
  · simp [hs]

theorem blk_empty (L : List ℕ) (n : ℕ) (ys : List Entry) (T : List ℕ) (s : ℕ)
    (hb : Blk T s (layL L n ys)) : Blk T s ((emptyRows ys).map Prod.fst) := by
  obtain ⟨pre, post, hT, hs⟩ := hb
  cases n with
  | zero => exact ⟨pre, post, by simpa [layL] using hT, hs⟩
  | succ n =>
    refine ⟨pre, L.flatMap (fun c => layL L n (tails c ys)) ++ post, ?_, hs⟩
    rw [hT, layL]; simp [List.append_assoc]

theorem tails_withHead (c y : ℕ) (ys : List Entry) :
    tails c (withHead y ys) = if c = y then tails y ys else [] := by
  induction ys with
  | nil => by_cases h : c = y <;> simp [withHead, tails, h]
  | cons e ys ih =>
    obtain ⟨i, w⟩ := e
    cases w with
    | nil =>
      have h0 : withHead y ((i,[])::ys) = withHead y ys := by simp [withHead]
      rw [h0, ih]
      by_cases h : c = y <;> simp [h, tails_nil_row]
    | cons z zs =>
      by_cases hz : z = y
      · subst hz
        have h0 : withHead z ((i,z::zs)::ys) = (i,z::zs) :: withHead z ys := by simp [withHead]
        rw [h0, tails_cons_row]
        by_cases hc : c = z
        · subst hc
          simp [ih, tails_cons_row]
        · simp [hc, Ne.symm hc, ih]
      · have h0 : withHead y ((i,z::zs)::ys) = withHead y ys := by simp [withHead, hz]
        rw [h0, ih]
        by_cases hc : c = y <;> simp [hc, tails_cons_row, hz]

theorem emptyRows_withHead (y : ℕ) (ys : List Entry) : emptyRows (withHead y ys) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  have hm := List.mem_filter.mp he
  have hh := hm.2
  rcases e with ⟨i, w⟩
  cases w with
  | nil => simp at hh
  | cons z zs => simp

theorem flatMap_single (L : List ℕ) (hL : L.Nodup) (y : ℕ) (hy : y ∈ L) (g : ℕ → List ℕ)
    (h : ∀ c, c ≠ y → g c = []) : L.flatMap g = g y := by
  induction L with
  | nil => simp at hy
  | cons a L ih =>
    obtain ⟨ha, hL'⟩ := List.nodup_cons.mp hL
    by_cases hay : a = y
    · subst hay
      have : L.flatMap g = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro c hc
        exact h c (fun e => ha (by rw [← e]; exact hc))
      simp [List.flatMap_cons, this]
    · have hy' : y ∈ L := by
        rcases List.mem_cons.mp hy with e | e
        · exact absurd e.symm hay
        · exact e
      simp [List.flatMap_cons, h a hay, ih hL' hy']

theorem layL_withHead (L : List ℕ) (hL : L.Nodup) (n y : ℕ) (hy : y ∈ L) (ys : List Entry) :
    layL L (n+1) (withHead y ys) = layL L n (tails y ys) := by
  rw [layL, emptyRows_withHead]
  simp only [tails_withHead, List.map_nil, List.nil_append]
  rw [flatMap_single L hL y hy (fun c => layL L n (if c = y then tails y ys else []))
    (fun c hc => by simp [hc, layL_nil])]
  simp

theorem sum_split (L : List ℕ) (hL : L.Nodup) (x : ℕ) (a b : ℕ → ℕ) :
    (L.map fun c => if c = x then a c else b c).sum =
      (if x ∈ L then a x else 0) + ((L.filter fun y => y ≠ x).map b).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    obtain ⟨hc, hL'⟩ := List.nodup_cons.mp hL
    by_cases h : c = x
    · subst h
      have hf : L.filter (fun y => y ≠ c) = L := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hc hy
      have h1 : (L.map fun c' => if c' = c then a c' else b c').sum =
          ((L.filter fun y => y ≠ c).map b).sum := by
        rw [hf]
        congr 1
        apply List.map_congr_left
        intro y hy
        have : y ≠ c := fun h => hc (by rw [← h]; exact hy)
        simp [this]
      simp [h1]
    · have h' : ¬ x = c := fun e => h e.symm
      have := ih hL'
      simp [h, h', this, Nat.add_left_comm]

theorem cntFlatMap {α : Type} (f : α → List Interval) (M : List α) (T : List ℕ) (id : ℕ) :
    S2.cnt (M.flatMap f) T id = (M.map fun a => S2.cnt (f a) T id).sum := by
  induction M with
  | nil => simp [S2.cnt, S2.selected_nil]
  | cons a M ih => rw [List.flatMap_cons, S2.cnt_append, ih, List.map_cons, List.sum_cons]

theorem starts_filter_len (L0 : List ℕ) (n : ℕ) (ys : List Entry) (x : ℕ) :
    ∀ (L : List ℕ) (off : ℕ), L.Nodup →
      ((starts L0 n ys L off).filter fun z => z.1 = x).length = if x ∈ L then 1 else 0 := by
  intro L
  induction L with
  | nil => intro off _; simp [starts]
  | cons c L ih =>
    intro off hL
    obtain ⟨hc, hL'⟩ := List.nodup_cons.mp hL
    by_cases h : c = x
    · subst h
      simp [starts, List.filter_cons, ih _ hL', hc]
    · have h' : ¬ x = c := fun e => h e.symm
      simp [starts, List.filter_cons, h, h', ih _ hL']

theorem sum_constα {α : Type} (M : List α) (c : ℕ) : (M.map fun _ => c).sum = M.length * c := by
  induction M with
  | nil => simp
  | cons a M ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem length_flatMap' {α β : Type} (f : α → List β) (M : List α) :
    (M.flatMap f).length = (M.map fun a => (f a).length).sum := by
  induction M with
  | nil => rfl
  | cons a M ih => rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

theorem length_terminalRanks (G : List ℕ) (id : ℕ) : (terminalRanks G id).length = G.count id := by
  induction G with
  | nil => simp [terminalRanks]
  | cons x G ih =>
    have h := S2.terminalRanks_append [x] G id
    have e : (x::G) = [x] ++ G := rfl
    have h1 : terminalRanks [x] id = if x = id then [0] else [] := by
      unfold terminalRanks
      by_cases hx : x = id <;> simp [hx]
    rw [e, h, List.length_append, List.length_map, ih, h1, List.count_append]
    by_cases hx : x = id <;> simp [hx, List.count_cons]

theorem shift_blockIv (o m : ℕ) : S2.shiftBy o (blockIv 0 m) = blockIv o m := by
  by_cases h : m = 0
  · simp [S2.shiftBy, blockIv, h]
  · simp [S2.shiftBy, blockIv, h] <;> omega

theorem blockIv_valid (m : ℕ) : ∀ q ∈ blockIv 0 m, q.1 ≤ q.2 ∧ q.2 < m := by
  intro q hq
  by_cases h : m = 0
  · simp [blockIv, h] at hq
  · simp [blockIv, h] at hq
    subst hq
    simp
    omega

theorem blockIv_length (s m : ℕ) : (blockIv s m).length ≤ 1 := by
  unfold blockIv; split <;> simp

theorem cnt_blockIv0 (G : List ℕ) (id : ℕ) : S2.cnt (blockIv 0 G.length) G id = G.count id := by
  unfold S2.cnt
  by_cases h0 : G.length = 0
  · have : G = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    simp [blockIv, S2.selected_nil, terminalRanks]
  · have hsel : selected (blockIv 0 G.length) (terminalRanks G id) = terminalRanks G id := by
      simp only [blockIv, if_neg h0, S2.selected_cons, S2.selected_nil, List.append_nil]
      unfold select
      apply List.filter_eq_self.mpr
      intro x hx
      have := S2.mem_terminalRanks_lt hx
      simp [In]
      omega
    rw [hsel, length_terminalRanks]

theorem blk_cnt {T G : List ℕ} {s : ℕ} (h : Blk T s G) (id : ℕ) :
    (∀ q ∈ blockIv s G.length, q.1 ≤ q.2 ∧ q.2 < T.length) ∧
      S2.cnt (blockIv s G.length) T id = G.count id := by
  obtain ⟨pre, post, hT, hs⟩ := h
  have := S2.seg hT hs.symm (blockIv 0 G.length) id (blockIv_valid _)
  rw [shift_blockIv] at this
  exact ⟨this.1, by rw [this.2, cnt_blockIv0]⟩

theorem cnt_nil (T : List ℕ) (id : ℕ) : S2.cnt [] T id = 0 := by
  simp [S2.cnt, S2.selected_nil]

theorem zeroEm_spec (id : ℕ) (L : List ℕ) (hL : L.Nodup) (T : List ℕ) :
    ∀ (P : Word) (n s : ℕ) (ys : List Entry), Blk T s (layL L n ys) → Alpha L ys → Short n ys →
      (∀ q ∈ zeroEm L P n s ys, q.1 ≤ q.2 ∧ q.2 < T.length) ∧
      S2.cnt (zeroEm L P n s ys) T id = zeroLevel id P ys := by
  intro P
  induction P with
  | nil =>
    intro n s ys hb hA hS
    have h := blk_cnt hb id
    rw [zeroEm, zeroLevel]
    exact ⟨h.1, by rw [h.2, count_layL id L hL n ys hA hS]⟩
  | cons x xs ih =>
    intro n s ys hb hA hS
    cases n with
    | zero =>
      rw [zeroEm, zeroLevel, tails_nil_short0 hS, zeroLevel_nil]
      exact ⟨by simp, cnt_nil T id⟩
    | succ n =>
      have hn := blk_children L n ys T s hb
      have hent : ∀ z ∈ (starts L n ys L (s + (emptyRows ys).length)).filter (fun z => z.1 = x),
          (∀ q ∈ zeroEm L xs n z.2 (tails z.1 ys), q.1 ≤ q.2 ∧ q.2 < T.length) ∧
          S2.cnt (zeroEm L xs n z.2 (tails z.1 ys)) T id = zeroLevel id xs (tails x ys) := by
        intro z hz
        have hz' := List.mem_filter.mp hz
        have hzx : z.1 = x := by simpa using hz'.2
        have hb' := hn z hz'.1
        have := ih n z.2 (tails z.1 ys) hb'.1 (alpha_tails hA z.1) (short_tails hS z.1)
        rw [hzx] at this ⊢
        exact this
      rw [zeroEm, zeroLevel]
      refine ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨z, hz, hq⟩ := List.mem_flatMap.mp hq
        exact (hent z hz).1 q hq
      · rw [cntFlatMap]
        have hmap : (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
            fun z => S2.cnt (zeroEm L xs n z.2 (tails z.1 ys)) T id) =
            (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
            fun _ => zeroLevel id xs (tails x ys)) :=
          List.map_congr_left (fun z hz => (hent z hz).2)
        rw [hmap, sum_constα, starts_filter_len L n ys x L _ hL]
        by_cases hx : x ∈ L
        · simp [hx]
        · simp [hx, tails_nil_of_not_mem hA hx, zeroLevel_nil]

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

theorem emitE_spec (id : ℕ) {L : List ℕ} {n : ℕ} {ys : List Entry} {T : List ℕ} {s : ℕ}
    (hb : Blk T s (layL L n ys)) (b : Prop) [Decidable b] :
    (∀ q ∈ (if b then blockIv s (emptyRows ys).length else []), q.1 ≤ q.2 ∧ q.2 < T.length) ∧
    S2.cnt (if b then blockIv s (emptyRows ys).length else []) T id =
      if b then tally id (fun _ => 1) (emptyRows ys) else 0 := by
  have h := blk_cnt (blk_empty L n ys T s hb) id
  rw [List.length_map, count_map_fst] at h
  by_cases hb' : b
  · simp only [if_pos hb']
    exact h
  · simp only [if_neg hb']
    exact ⟨by simp, cnt_nil T id⟩

theorem stepEm_spec (id : ℕ) (L : List ℕ) (hL : L.Nodup) (T : List ℕ) (k : ℕ)
    (prev : Word → ℕ → ℕ → List Entry → List Interval)
    (hprev : ∀ (P : Word) (n s : ℕ) (ys : List Entry), Blk T s (layL L n ys) → Alpha L ys →
      Short n ys → (∀ q ∈ prev P n s ys, q.1 ≤ q.2 ∧ q.2 < T.length) ∧
        S2.cnt (prev P n s ys) T id = gr id L k P ys) :
    ∀ (P : Word) (n s : ℕ) (ys : List Entry), Blk T s (layL L n ys) → Alpha L ys → Short n ys →
      (∀ q ∈ stepEm L k prev P n s ys, q.1 ≤ q.2 ∧ q.2 < T.length) ∧
      S2.cnt (stepEm L k prev P n s ys) T id = gr id L (k+1) P ys := by
  intro P
  have hg' : ∀ (P : Word) (ys' : List Entry),
      gr id L (k+1) P ys' = stepLevel id L k (gr id L k) P ys' := fun _ _ => rfl
  induction P with
  | nil =>
    intro n s ys hb hA hS
    have h := blk_cnt hb id
    rw [stepEm, hg', stepLevel]
    exact ⟨h.1, by rw [h.2, count_layL id L hL n ys hA hS]⟩
  | cons x xs ih =>
    intro n s ys hb hA hS
    have hE := emitE_spec id hb (xs.length ≤ k)
    have hEw : tally id (fun _ => reports k xs []) (emptyRows ys) =
        if xs.length ≤ k then tally id (fun _ => 1) (emptyRows ys) else 0 := by
      rw [tally_const_mul, reports_empty]
      by_cases h : xs.length ≤ k <;> simp [h]
    cases n with
    | zero =>
      have hfirst : stepLevel id L k (gr id L k) xs (tails x ys) = 0 := by
        rw [tails_nil_short0 hS, ← hg']
        exact gr_nil id L hL (k+1) xs
      have hrest : ((L.filter fun y => y ≠ x).map fun y =>
          gr id L k xs (withHead y ys) + gr id L k (x::xs) (tails y ys) +
            gr id L k xs (tails y ys)).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
        rw [withHead_nil_short0 hS, tails_nil_short0 hS, gr_nil id L hL, gr_nil id L hL] <;> rfl
      rw [stepEm]
      refine ⟨hE.1, ?_⟩
      rw [hE.2, hg', stepLevel, hfirst, hEw, hrest]
      simp
    | succ n =>
      have hn := blk_children L n ys T s hb
      have hent : ∀ z ∈ starts L n ys L (s + (emptyRows ys).length),
          (∀ q ∈ (if z.1 = x then stepEm L k prev xs n z.2 (tails z.1 ys) else
              prev xs (n+1) z.2 (withHead z.1 ys) ++ prev (x::xs) n z.2 (tails z.1 ys) ++
                prev xs n z.2 (tails z.1 ys)), q.1 ≤ q.2 ∧ q.2 < T.length) ∧
          S2.cnt (if z.1 = x then stepEm L k prev xs n z.2 (tails z.1 ys) else
              prev xs (n+1) z.2 (withHead z.1 ys) ++ prev (x::xs) n z.2 (tails z.1 ys) ++
                prev xs n z.2 (tails z.1 ys)) T id = Vstep id L k x xs ys z.1 := by
        intro z hz
        obtain ⟨hbz, hzL⟩ := hn z hz
        by_cases hzx : z.1 = x
        · simp only [if_pos hzx, Vstep]
          exact ih n z.2 (tails z.1 ys) hbz (alpha_tails hA z.1) (short_tails hS z.1)
        · have h1 := hprev xs (n+1) z.2 (withHead z.1 ys)
            (by rw [layL_withHead L hL n z.1 hzL]; exact hbz)
            (alpha_withHead hA z.1) (short_withHead hS z.1)
          have h2 := hprev (x::xs) n z.2 (tails z.1 ys) hbz (alpha_tails hA z.1)
            (short_tails hS z.1)
          have h3 := hprev xs n z.2 (tails z.1 ys) hbz (alpha_tails hA z.1) (short_tails hS z.1)
          simp only [if_neg hzx, Vstep]
          refine ⟨?_, ?_⟩
          · intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact h1.1 q hq
              · exact h2.1 q hq
            · exact h3.1 q hq
          · rw [S2.cnt_append, S2.cnt_append, h1.2, h2.2, h3.2]
      rw [stepEm]
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨z, hz, hq⟩ := List.mem_flatMap.mp hq
          exact (hent z hz).1 q hq
        · exact hE.1 q hq
      · rw [S2.cnt_append, cntFlatMap, hE.2]
        have hsum : ((starts L n ys L (s + (emptyRows ys).length)).map fun z =>
            S2.cnt (if z.1 = x then stepEm L k prev xs n z.2 (tails z.1 ys) else
              prev xs (n+1) z.2 (withHead z.1 ys) ++ prev (x::xs) n z.2 (tails z.1 ys) ++
                prev xs n z.2 (tails z.1 ys)) T id).sum = (L.map (Vstep id L k x xs ys)).sum := by
          rw [← starts_sum L n ys (Vstep id L k x xs ys) L (s + (emptyRows ys).length)]
          congr 1
          exact List.map_congr_left (fun z hz => (hent z hz).2)
        have hsplit : (L.map (Vstep id L k x xs ys)).sum =
            (if x ∈ L then gr id L (k+1) xs (tails x ys) else 0) +
            ((L.filter fun y => y ≠ x).map fun c =>
              gr id L k xs (withHead c ys) + gr id L k (x::xs) (tails c ys) +
                gr id L k xs (tails c ys)).sum :=
          sum_split L hL x (fun c => gr id L (k+1) xs (tails c ys))
            (fun c => gr id L k xs (withHead c ys) + gr id L k (x::xs) (tails c ys) +
              gr id L k xs (tails c ys))
        have hx : (if x ∈ L then gr id L (k+1) xs (tails x ys) else 0) =
            stepLevel id L k (gr id L k) xs (tails x ys) := by
          by_cases hxL : x ∈ L
          · rw [if_pos hxL, hg']
          · rw [if_neg hxL, tails_nil_of_not_mem hA hxL, ← hg']
            exact (gr_nil id L hL (k+1) xs).symm
        rw [hsum, hsplit, hx, hg', stepLevel, hEw]
        ring

theorem grEm_spec (id : ℕ) (L : List ℕ) (hL : L.Nodup) (T : List ℕ) :
    ∀ (k : ℕ) (P : Word) (n s : ℕ) (ys : List Entry), Blk T s (layL L n ys) → Alpha L ys →
      Short n ys → (∀ q ∈ grEm L k P n s ys, q.1 ≤ q.2 ∧ q.2 < T.length) ∧
        S2.cnt (grEm L k P n s ys) T id = gr id L k P ys := by
  intro k
  induction k with
  | zero =>
    intro P n s ys hb hA hS
    rw [grEm, gr]
    exact zeroEm_spec id L hL T P n s ys hb hA hS
  | succ k ih =>
    intro P n s ys hb hA hS
    rw [grEm]
    exact stepEm_spec id L hL T k (grEm L k) ih P n s ys hb hA hS

theorem zeroEm_length (L : List ℕ) (hL : L.Nodup) :
    ∀ (P : Word) (n s : ℕ) (ys : List Entry), (zeroEm L P n s ys).length ≤ zeroWork P := by
  intro P
  induction P with
  | nil => intro n s ys; simpa [zeroEm, zeroWork] using blockIv_length s (layL L n ys).length
  | cons x xs ih =>
    intro n s ys
    cases n with
    | zero => simp [zeroEm, zeroWork]
    | succ n =>
      rw [zeroEm, length_flatMap']
      have h1 : (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
          fun z => (zeroEm L xs n z.2 (tails z.1 ys)).length).sum ≤
          (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
          fun _ => zeroWork xs).sum := by
        apply List.sum_le_sum
        intro z _
        exact ih n z.2 (tails z.1 ys)
      rw [sum_constα, starts_filter_len L n ys x L _ hL] at h1
      have : (if x ∈ L then 1 else 0) * zeroWork xs ≤ zeroWork xs := by
        split <;> simp
      simp only [zeroWork]
      omega

theorem stepEm_length (L : List ℕ) (hL : L.Nodup) (k : ℕ)
    (prev : Word → ℕ → ℕ → List Entry → List Interval)
    (hprev : ∀ P n s ys, (prev P n s ys).length ≤ grWork L k P) :
    ∀ (P : Word) (n s : ℕ) (ys : List Entry),
      (stepEm L k prev P n s ys).length ≤ stepWork L (grWork L k) P := by
  intro P
  induction P with
  | nil => intro n s ys; simpa [stepEm, stepWork] using blockIv_length s (layL L n ys).length
  | cons x xs ih =>
    intro n s ys
    have hE : (if xs.length ≤ k then blockIv s (emptyRows ys).length else []).length ≤ 1 := by
      split
      · exact blockIv_length _ _
      · simp
    cases n with
    | zero =>
      rw [stepEm]
      have : 1 ≤ stepWork L (grWork L k) (x::xs) := by simp only [stepWork]; omega
      omega
    | succ n =>
      rw [stepEm, List.length_append, length_flatMap']
      have h1 : ((starts L n ys L (s + (emptyRows ys).length)).map fun z =>
          (if z.1 = x then stepEm L k prev xs n z.2 (tails z.1 ys) else
            prev xs (n+1) z.2 (withHead z.1 ys) ++ prev (x::xs) n z.2 (tails z.1 ys) ++
              prev xs n z.2 (tails z.1 ys)).length).sum ≤
          ((starts L n ys L (s + (emptyRows ys).length)).map fun z =>
            (fun c => if c = x then stepWork L (grWork L k) xs
              else 1 + grWork L k xs + grWork L k (x::xs) + grWork L k xs) z.1).sum := by
        apply List.sum_le_sum
        intro z _
        by_cases hzx : z.1 = x
        · simp only [if_pos hzx]
          exact ih n z.2 (tails z.1 ys)
        · simp only [if_neg hzx, List.length_append]
          have a := hprev xs (n+1) z.2 (withHead z.1 ys)
          have b := hprev (x::xs) n z.2 (tails z.1 ys)
          have c := hprev xs n z.2 (tails z.1 ys)
          omega
      rw [starts_sum L n ys (fun c => if c = x then stepWork L (grWork L k) xs
            else 1 + grWork L k xs + grWork L k (x::xs) + grWork L k xs) L _,
        sum_split L hL x (fun _ => stepWork L (grWork L k) xs)
          (fun _ => 1 + grWork L k xs + grWork L k (x::xs) + grWork L k xs), sum_constα] at h1
      have hxA : (if x ∈ L then stepWork L (grWork L k) xs else 0) ≤ stepWork L (grWork L k) xs := by
        split <;> simp
      simp only [stepWork, sum_constα]
      nlinarith [h1, hxA, hE]

theorem grEm_length_le (L : List ℕ) (hL : L.Nodup) :
    ∀ (k : ℕ) (P : Word) (n s : ℕ) (ys : List Entry), (grEm L k P n s ys).length ≤ grWork L k P := by
  intro k
  induction k with
  | zero => intro P n s ys; rw [grEm, grWork]; exact zeroEm_length L hL P n s ys
  | succ k ih =>
    intro P n s ys
    rw [grEm, grWork]
    exact stepEm_length L hL k (grEm L k) ih P n s ys

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles

theorem grH_nil (id : ℕ) (L : List ℕ) (hL : L.Nodup) (P : Word) (k : ℕ) : grH id L P k [] = 0 := by
  rw [grH_exact id L hL P k [] (fun e he => by simp at he)]
  rfl

theorem hEm_spec (id : ℕ) (L : List ℕ) (hL : L.Nodup) (T : List ℕ) :
    ∀ (P : Word) (k n s : ℕ) (ys : List Entry), Blk T s (layL L n ys) → Alpha L ys → Short n ys →
      (∀ q ∈ hEm L P k n s ys, q.1 ≤ q.2 ∧ q.2 < T.length) ∧
        S2.cnt (hEm L P k n s ys) T id = grH id L P k ys := by
  intro P
  induction P with
  | nil =>
    intro k n s ys hb hA hS
    have h := blk_cnt hb id
    rw [hEm, grH]
    exact ⟨h.1, by rw [h.2, count_layL id L hL n ys hA hS]⟩
  | cons x xs ih =>
    intro k n s ys hb hA hS
    cases n with
    | zero =>
      cases k with
      | zero =>
        rw [hEm, grH, tails_nil_short0 hS, grH_nil id L hL]
        exact ⟨by simp, cnt_nil T id⟩
      | succ k =>
        rw [hEm, grH, tails_nil_short0 hS, grH_nil id L hL]
        have : ((L.filter fun y => y ≠ x).map fun y => grH id L xs k (tails y ys)).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
          rw [tails_nil_short0 hS, grH_nil id L hL]
        rw [this]
        exact ⟨by simp, cnt_nil T id⟩
    | succ n =>
      have hn := blk_children L n ys T s hb
      cases k with
      | zero =>
        have hent : ∀ z ∈ (starts L n ys L (s + (emptyRows ys).length)).filter (fun z => z.1 = x),
            (∀ q ∈ hEm L xs 0 n z.2 (tails z.1 ys), q.1 ≤ q.2 ∧ q.2 < T.length) ∧
            S2.cnt (hEm L xs 0 n z.2 (tails z.1 ys)) T id = grH id L xs 0 (tails x ys) := by
          intro z hz
          have hz' := List.mem_filter.mp hz
          have hzx : z.1 = x := by simpa using hz'.2
          have hb' := hn z hz'.1
          have := ih 0 n z.2 (tails z.1 ys) hb'.1 (alpha_tails hA z.1) (short_tails hS z.1)
          rw [hzx] at this ⊢
          exact this
        rw [hEm, grH]
        refine ⟨?_, ?_⟩
        · intro q hq
          obtain ⟨z, hz, hq⟩ := List.mem_flatMap.mp hq
          exact (hent z hz).1 q hq
        · rw [cntFlatMap]
          have hmap : (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
              fun z => S2.cnt (hEm L xs 0 n z.2 (tails z.1 ys)) T id) =
              (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
              fun _ => grH id L xs 0 (tails x ys)) :=
            List.map_congr_left (fun z hz => (hent z hz).2)
          rw [hmap, sum_constα, starts_filter_len L n ys x L _ hL]
          by_cases hx : x ∈ L
          · simp [hx]
          · simp [hx, tails_nil_of_not_mem hA hx, grH_nil id L hL]
      | succ k =>
        have hent : ∀ z ∈ starts L n ys L (s + (emptyRows ys).length),
            (∀ q ∈ (if z.1 = x then hEm L xs (k+1) n z.2 (tails z.1 ys)
                else hEm L xs k n z.2 (tails z.1 ys)), q.1 ≤ q.2 ∧ q.2 < T.length) ∧
            S2.cnt (if z.1 = x then hEm L xs (k+1) n z.2 (tails z.1 ys)
                else hEm L xs k n z.2 (tails z.1 ys)) T id = VstepH id L k x xs ys z.1 := by
          intro z hz
          obtain ⟨hbz, hzL⟩ := hn z hz
          by_cases hzx : z.1 = x
          · simp only [if_pos hzx, VstepH]
            exact ih (k+1) n z.2 (tails z.1 ys) hbz (alpha_tails hA z.1) (short_tails hS z.1)
          · simp only [if_neg hzx, VstepH]
            exact ih k n z.2 (tails z.1 ys) hbz (alpha_tails hA z.1) (short_tails hS z.1)
        rw [hEm]
        refine ⟨?_, ?_⟩
        · intro q hq
          obtain ⟨z, hz, hq⟩ := List.mem_flatMap.mp hq
          exact (hent z hz).1 q hq
        · rw [cntFlatMap]
          have hsum : ((starts L n ys L (s + (emptyRows ys).length)).map fun z =>
              S2.cnt (if z.1 = x then hEm L xs (k+1) n z.2 (tails z.1 ys)
                else hEm L xs k n z.2 (tails z.1 ys)) T id).sum =
              (L.map (VstepH id L k x xs ys)).sum := by
            rw [← starts_sum L n ys (VstepH id L k x xs ys) L (s + (emptyRows ys).length)]
            congr 1
            exact List.map_congr_left (fun z hz => (hent z hz).2)
          have hsplit : (L.map (VstepH id L k x xs ys)).sum =
              (if x ∈ L then grH id L xs (k+1) (tails x ys) else 0) +
              ((L.filter fun y => y ≠ x).map fun c => grH id L xs k (tails c ys)).sum :=
            sum_split L hL x (fun c => grH id L xs (k+1) (tails c ys))
              (fun c => grH id L xs k (tails c ys))
          rw [hsum, hsplit, grH]
          by_cases hx : x ∈ L
          · simp [hx]
          · simp [hx, tails_nil_of_not_mem hA hx, grH_nil id L hL]

theorem hEm_length_le (L : List ℕ) (hL : L.Nodup) :
    ∀ (P : Word) (k n s : ℕ) (ys : List Entry), (hEm L P k n s ys).length ≤ grHWork L P k := by
  intro P
  induction P with
  | nil => intro k n s ys; simpa [hEm, grHWork] using blockIv_length s (layL L n ys).length
  | cons x xs ih =>
    intro k n s ys
    cases n with
    | zero => cases k <;> simp [hEm, grHWork]
    | succ n =>
      cases k with
      | zero =>
        rw [hEm, length_flatMap']
        have h1 : (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
            fun z => (hEm L xs 0 n z.2 (tails z.1 ys)).length).sum ≤
            (((starts L n ys L (s + (emptyRows ys).length)).filter fun z => z.1 = x).map
            fun _ => grHWork L xs 0).sum := by
          apply List.sum_le_sum
          intro z _
          exact ih 0 n z.2 (tails z.1 ys)
        rw [sum_constα, starts_filter_len L n ys x L _ hL] at h1
        have : (if x ∈ L then 1 else 0) * grHWork L xs 0 ≤ grHWork L xs 0 := by
          split <;> simp
        simp only [grHWork]
        omega
      | succ k =>
        rw [hEm, length_flatMap']
        have h1 : ((starts L n ys L (s + (emptyRows ys).length)).map fun z =>
            (if z.1 = x then hEm L xs (k+1) n z.2 (tails z.1 ys)
              else hEm L xs k n z.2 (tails z.1 ys)).length).sum ≤
            ((starts L n ys L (s + (emptyRows ys).length)).map fun z =>
              (fun c => if c = x then grHWork L xs (k+1) else 1 + grHWork L xs k) z.1).sum := by
          apply List.sum_le_sum
          intro z _
          by_cases hzx : z.1 = x
          · simp only [if_pos hzx]
            exact ih (k+1) n z.2 (tails z.1 ys)
          · simp only [if_neg hzx]
            have := ih k n z.2 (tails z.1 ys)
            omega
        rw [starts_sum L n ys (fun c => if c = x then grHWork L xs (k+1) else 1 + grHWork L xs k) L _,
          sum_split L hL x (fun _ => grHWork L xs (k+1)) (fun _ => 1 + grHWork L xs k),
          sum_constα] at h1
        have hxA : (if x ∈ L then grHWork L xs (k+1) else 0) ≤ grHWork L xs (k+1) := by
          split <;> simp
        simp only [grHWork, sum_constα]
        nlinarith [h1, hxA]

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles GroupRouting

theorem short_fuelOf (ys : List Entry) : Short (fuelOf ys) ys := by
  induction ys with
  | nil => intro e he; simp at he
  | cons e' ys ih =>
    intro e he
    unfold fuelOf at *
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := ih e he
      omega

theorem blk_bstarts (T : List ℕ) :
    ∀ (bs : List Bucket) (off : ℕ) (pre post : List ℕ),
      T = pre ++ bs.flatMap bucketLab ++ post → pre.length = off →
      ∀ z ∈ bstarts bs off, Blk T z.2 (bucketLab z.1) := by
  intro bs
  induction bs with
  | nil => intro off pre post _ _ z hz; simp [bstarts] at hz
  | cons b bs ih =>
    intro off pre post hT hoff z hz
    simp only [bstarts, List.mem_cons] at hz
    rcases hz with rfl | hz
    · refine ⟨pre, bs.flatMap bucketLab ++ post, ?_, hoff⟩
      rw [hT]; simp [List.flatMap_cons, List.append_assoc]
    · refine ih (off + (bucketLab b).length) (pre ++ bucketLab b) post ?_ ?_ z hz
      · rw [hT]; simp [List.flatMap_cons, List.append_assoc]
      · simp [hoff]

theorem bstarts_sum (V : Bucket → ℕ) :
    ∀ (bs : List Bucket) (off : ℕ), ((bstarts bs off).map fun z => V z.1).sum = (bs.map V).sum := by
  intro bs
  induction bs with
  | nil => intro off; rfl
  | cons b bs ih => intro off; simp [bstarts, ih]

theorem bucket_sweep (F : List Entry → ℕ) (hF : F [] = 0) (d : ℕ) :
    ∀ (bs : List Bucket), bs.Pairwise (fun a b => a.1 < b.1) →
      (bs.map fun b => if b.1 = d then F b.2 else 0).sum = F (contentsOf bs d) := by
  intro bs
  induction bs with
  | nil => intro _; simp [contentsOf, hF]
  | cons b bs ih =>
    intro hP
    obtain ⟨hb, hP'⟩ := List.pairwise_cons.mp hP
    obtain ⟨j, ys⟩ := b
    by_cases h : j = d
    · subst h
      have hrest : (bs.map fun b => if b.1 = j then F b.2 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hv
        have := hb b' hb'
        have hne : b'.1 ≠ j := Nat.ne_of_gt this
        simp [hne]
      simp [contentsOf, List.lookup_cons, hrest]
    · have := ih hP'
      simpa [contentsOf, List.lookup_cons, h, beq_eq_false_iff_ne.mpr (Ne.symm h)] using this

theorem bucketEm_spec (edit : Bool) (id k : ℕ) (r p : Word) (T : List ℕ) (b : Bucket) (off : ℕ)
    (hb : Blk T off (bucketLab b)) (hd : b.1 = lcp r p) :
    (∀ q ∈ bucketEm edit k r p off b.2, q.1 ≤ q.2 ∧ q.2 < T.length) ∧
      S2.cnt (bucketEm edit k r p off b.2) T id = tally id (atQuery edit k r p) b.2 := by
  have hA := alpha_alphabetOf (dropRows (lcp r p) b.2)
  have hL := nodup_alphabetOf (dropRows (lcp r p) b.2)
  have hS := short_fuelOf (dropRows (lcp r p) b.2)
  have hb' : Blk T off (layL (alphabetOf (dropRows (lcp r p) b.2))
      (fuelOf (dropRows (lcp r p) b.2)) (dropRows (lcp r p) b.2)) := by
    unfold bucketLab at hb
    rw [hd] at hb
    exact hb
  cases edit with
  | true =>
    have h := grEm_spec id _ hL T (k+1) (p.drop (lcp r p)) _ off _ hb' hA hS
    refine ⟨h.1, ?_⟩
    have e : bucketEm true k r p off b.2 =
        grEm (alphabetOf (dropRows (lcp r p) b.2)) (k+1) (p.drop (lcp r p))
          (fuelOf (dropRows (lcp r p) b.2)) off (dropRows (lcp r p) b.2) := rfl
    rw [e, h.2, ← eqCountE_eq]
    rfl
  | false =>
    have h := hEm_spec id _ hL T (p.drop (lcp r p)) (k+1) _ off _ hb' hA hS
    refine ⟨h.1, ?_⟩
    have e : bucketEm false k r p off b.2 =
        hEm (alphabetOf (dropRows (lcp r p) b.2)) (p.drop (lcp r p)) (k+1)
          (fuelOf (dropRows (lcp r p) b.2)) off (dropRows (lcp r p) b.2) := rfl
    rw [e, h.2, ← eqCountH_eq]
    rfl

theorem eqS1_spec (edit : Bool) (k id : ℕ) (r p : Word) (xs : List Entry)
    (hkeys : (bins (fun x => lcp r x.2) xs).Pairwise (fun a b => a.1 < b.1)) :
    (∀ q ∈ eqEmitS1 edit k r p xs, q.1 ≤ q.2 ∧ q.2 < (eqLabS1 k r xs).length) ∧
      S2.cnt (eqEmitS1 edit k r p xs) (eqLabS1 k r xs) id =
        tally id (atQuery edit k r p) (contentsOf (bins (fun x => lcp r x.2) xs) (lcp r p)) := by
  have hblk := blk_bstarts (eqLabS1 k r xs) (bins (fun x => lcp r x.2) xs) 0 [] []
    (by simp [eqLabS1]) rfl
  have hent : ∀ z ∈ bstarts (bins (fun x => lcp r x.2) xs) 0,
      (∀ q ∈ (if z.1.1 = lcp r p then bucketEm edit k r p z.2 z.1.2 else []),
        q.1 ≤ q.2 ∧ q.2 < (eqLabS1 k r xs).length) ∧
      S2.cnt (if z.1.1 = lcp r p then bucketEm edit k r p z.2 z.1.2 else []) (eqLabS1 k r xs) id =
        (fun b : Bucket => if b.1 = lcp r p then tally id (atQuery edit k r p) b.2 else 0) z.1 := by
    intro z hz
    by_cases hd : z.1.1 = lcp r p
    · simp only [if_pos hd]
      exact bucketEm_spec edit id k r p _ z.1 z.2 (hblk z hz) hd
    · simp only [if_neg hd]
      exact ⟨by simp, cnt_nil _ _⟩
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨z, hz, hq⟩ := List.mem_flatMap.mp hq
    exact (hent z hz).1 q hq
  · unfold eqEmitS1
    rw [cntFlatMap]
    have hsum : ((bstarts (bins (fun x => lcp r x.2) xs) 0).map fun z =>
        S2.cnt (if z.1.1 = lcp r p then bucketEm edit k r p z.2 z.1.2 else []) (eqLabS1 k r xs) id).sum =
        ((bins (fun x => lcp r x.2) xs).map fun b : Bucket =>
          if b.1 = lcp r p then tally id (atQuery edit k r p) b.2 else 0).sum := by
      rw [← bstarts_sum (fun b : Bucket => if b.1 = lcp r p then tally id (atQuery edit k r p) b.2 else 0)]
      congr 1
      exact List.map_congr_left (fun z hz => (hent z hz).2)
    rw [hsum]
    exact bucket_sweep (tally id (atQuery edit k r p)) rfl (lcp r p) _ hkeys

theorem equalDepth_spec (edit : Bool) (k id : ℕ) (r p : Word) (xs : List Entry)
    (hkeys : (bins (fun x => lcp r x.2) xs).Pairwise (fun a b => a.1 < b.1))
    (hE : EqRowsLaw r p xs) :
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    (∀ q ∈ eqEmitS1 edit k r p xs, q.1 ≤ q.2 ∧ q.2 < (eqLabS1 k r xs).length) ∧
      S2.cnt (eqEmitS1 edit k r p xs) (eqLabS1 k r xs) id =
        tally id (atQuery edit k r p) (g.equal.toList.flatMap fun i => contentsOf bs i.1) := by
  intro bs g
  have h := eqS1_spec edit k id r p xs hkeys
  have hE' : g.equal.toList.flatMap (fun i => contentsOf bs i.1) = contentsOf bs (lcp r p) := hE
  rw [hE']
  exact h

theorem direct2_upper (buckets : BucketLaw) (id : ℕ) (r p : Word) (xs : List Entry) :
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    tally id (fun _ => 1) (g.upper.flatMap fun t => grouped bs (members t)) =
      tally id (fun _ => 1) (xs.filter fun e => decide (lcp r p < lcp r e.2)) := by
  intro bs g
  obtain ⟨_, _, hu, _⟩ := buckets (fun e => lcp r e.2) xs (lcp r p)
  unfold tally
  exact (hu.map _).sum_eq

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix

theorem grHLeaves_sum (id : ℕ) (L : List ℕ) :
    ∀ (P : Word) (k : ℕ) (ys : List Entry), leafSum id (grHLeaves L P k ys) = grH id L P k ys := by
  intro P
  induction P with
  | nil => intro k ys; simp [grHLeaves, grH, leafSum]
  | cons x xs ih =>
    intro k ys
    cases k with
    | zero => rw [grHLeaves, grH, ih]
    | succ k =>
      rw [grHLeaves, grH, leafSum_append, ih, leafSum_flatMap]
      congr 1
      apply congrArg
      apply List.map_congr_left
      intro y _
      rw [ih]

theorem eqCountH_leaves (k id : ℕ) (r p : Word) (E : List Entry) :
    eqCountH k id r p E =
      leafSum id (grHLeaves (alphabetOf (dropRows (lcp r p) E)) (p.drop (lcp r p)) (k+1)
        (dropRows (lcp r p) E)) := by
  unfold eqCountH
  rw [grHLeaves_sum]

theorem grHLeaves_length_le (L : List ℕ) :
    ∀ (P : Word) (k : ℕ) (ys : List Entry), (grHLeaves L P k ys).length ≤ grHWork L P k := by
  intro P
  induction P with
  | nil => intro k ys; simp [grHLeaves, grHWork]
  | cons x xs ih =>
    intro k ys
    cases k with
    | zero =>
      have := ih 0 (tails x ys)
      simp only [grHLeaves, grHWork]
      omega
    | succ k =>
      simp only [grHLeaves, grHWork, List.length_append, length_flatMap']
      have h1 := ih (k+1) (tails x ys)
      have hs : ((L.filter fun y => y ≠ x).map fun y => (grHLeaves L xs k (tails y ys)).length).sum ≤
          ((L.filter fun y => y ≠ x).map fun _ => 1 + grHWork L xs k).sum := by
        apply List.sum_le_sum
        intro y _
        have := ih k (tails y ys)
        omega
      omega

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles GroupRouting

theorem eqLayoutS1 (edit : Bool) (k : ℕ) (p : Word) (xs : List Entry)
    (hkeys : (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs).Pairwise
      (fun a b => a.1 < b.1))
    (hE : EqRowsLaw (MajorityReference.heavy (xs.map Prod.snd)) p xs) :
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    (∀ q ∈ eqEmitS1 edit k r p xs, q.1 ≤ q.2 ∧ q.2 < (eqLabS1 k r xs).length) ∧
    ∀ id, S2.cnt (eqEmitS1 edit k r p xs) (eqLabS1 k r xs) id =
      eqCount edit k id r p (g.equal.toList.flatMap fun i => contentsOf bs i.1) := by
  intro r bs g
  refine ⟨(equalDepth_spec edit k 0 r p xs hkeys hE).1, fun id => ?_⟩
  rw [(equalDepth_spec edit k id r p xs hkeys hE).2, eqCount_eq]

theorem eqLeafS1 (k : ℕ) (p : Word) (xs : List Entry)
    (hkeys : (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs).Pairwise
      (fun a b => a.1 < b.1))
    (hE : EqRowsLaw (MajorityReference.heavy (xs.map Prod.snd)) p xs) :
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    let E := g.equal.toList.flatMap fun i => contentsOf bs i.1
    (∀ q ∈ eqEmitS1 true k r p xs, q.1 ≤ q.2 ∧ q.2 < (eqLabS1 k r xs).length) ∧
    ∀ id, S2.cnt (eqEmitS1 true k r p xs) (eqLabS1 k r xs) id =
      leafSum id (grLeaves (alphabetOf (dropRows (lcp r p) E)) (k + 1) (p.drop (lcp r p))
        (dropRows (lcp r p) E)) := by
  intro r bs g E
  refine ⟨(eqLayoutS1 true k p xs hkeys hE).1, fun id => ?_⟩
  rw [(eqLayoutS1 true k p xs hkeys hE).2 id]
  show eqCountE k id r p E = _
  exact eqCountE_leaves k id r p E

theorem eqLeafS1H (k : ℕ) (p : Word) (xs : List Entry)
    (hkeys : (bins (fun x => lcp (MajorityReference.heavy (xs.map Prod.snd)) x.2) xs).Pairwise
      (fun a b => a.1 < b.1))
    (hE : EqRowsLaw (MajorityReference.heavy (xs.map Prod.snd)) p xs) :
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) xs
    let g := ErrataBuckets.splitAt bs (lcp r p)
    let E := g.equal.toList.flatMap fun i => contentsOf bs i.1
    (∀ q ∈ eqEmitS1 false k r p xs, q.1 ≤ q.2 ∧ q.2 < (eqLabS1 k r xs).length) ∧
    ∀ id, S2.cnt (eqEmitS1 false k r p xs) (eqLabS1 k r xs) id =
      leafSum id (grHLeaves (alphabetOf (dropRows (lcp r p) E)) (p.drop (lcp r p)) (k + 1)
        (dropRows (lcp r p) E)) := by
  intro r bs g E
  refine ⟨(eqLayoutS1 false k p xs hkeys hE).1, fun id => ?_⟩
  rw [(eqLayoutS1 false k p xs hkeys hE).2 id]
  show eqCountH k id r p E = _
  exact eqCountH_leaves k id r p E

theorem eqEmit_length_le (edit : Bool) (k : ℕ) (r p : Word) (xs : List Entry)
    (hkeys : (bins (fun x => lcp r x.2) xs).Pairwise (fun a b => a.1 < b.1)) :
    (eqEmitS1 edit k r p xs).length ≤
      ((bins (fun x => lcp r x.2) xs).map fun b : Bucket =>
        if b.1 = lcp r p then
          (if edit then grWork (alphabetOf (dropRows (lcp r p) b.2)) (k+1) (p.drop (lcp r p))
           else grHWork (alphabetOf (dropRows (lcp r p) b.2)) (p.drop (lcp r p)) (k+1)) else 0).sum := by
  unfold eqEmitS1
  rw [length_flatMap']
  have h1 : ((bstarts (bins (fun x => lcp r x.2) xs) 0).map fun z =>
      (if z.1.1 = lcp r p then bucketEm edit k r p z.2 z.1.2 else []).length).sum ≤
      ((bstarts (bins (fun x => lcp r x.2) xs) 0).map fun z =>
        (fun b : Bucket => if b.1 = lcp r p then
          (if edit then grWork (alphabetOf (dropRows (lcp r p) b.2)) (k+1) (p.drop (lcp r p))
           else grHWork (alphabetOf (dropRows (lcp r p) b.2)) (p.drop (lcp r p)) (k+1)) else 0) z.1).sum := by
    apply List.sum_le_sum
    intro z _
    by_cases hd : z.1.1 = lcp r p
    · simp only [if_pos hd]
      cases edit with
      | true =>
        exact grEm_length_le _ (nodup_alphabetOf _) (k+1) _ _ _ _
      | false =>
        exact hEm_length_le _ (nodup_alphabetOf _) _ (k+1) _ _ _
    · simp [hd]
  exact h1.trans_eq (bstarts_sum (fun b : Bucket => if b.1 = lcp r p then
    (if edit then grWork (alphabetOf (dropRows (lcp r p) b.2)) (k+1) (p.drop (lcp r p))
     else grHWork (alphabetOf (dropRows (lcp r p) b.2)) (p.drop (lcp r p)) (k+1)) else 0) _ _)

end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups GroupRouting ErrataBuckets ErrataDivergence PairedStaticRectangles
theorem bucket_partition_local : BucketLaw := by
  intro tag db key
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp];intros;omega)
      (by simp [cmp];intros;omega) db
    simpa only [cmp,decide_eq_true_eq] using h
  let bs := bins tag db
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  have hp : (weights bs).Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_map.mpr h.2.1
  have pos : ∀ i ∈ weights bs, 0 < i.2 := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (h.2.2 b hb).1
  let f := Nat.log 2 (mass (weights bs)) + 1
  let g := DynApproxIdx.Main.ErrataBuckets.splitAt bs key
  obtain ⟨ec,sc⟩ := build_exact f (weights bs) pos (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) key
  obtain ⟨join,hl,hm,hu⟩ := route_correct key (build f (weights bs)) (ec.symm ▸ hp)
  rw [ec] at join
  change payload g.lower ++ g.equal.toList ++ payload g.upper = weights bs at join
  have joined : (grouped bs (payload g.lower) ++ grouped bs g.equal.toList ++
      grouped bs (payload g.upper)).Perm db := by
    have a := congrArg (grouped bs) join
    rw [all_groups h.2.1,h.1] at a
    simp only [grouped,List.flatMap_append] at a ⊢
    rw [a]
    exact List.mergeSort_perm db cmp
  obtain ⟨l,m,u⟩ := three tag key joined
    (group_tag h.2 (fun i hi => by rw [← join];simp [hi]) (p := fun n => n < key) hl)
    (group_tag h.2 (fun i hi => by rw [← join];simp [hi]) (p := fun n => n = key) hm)
    (group_tag h.2 (fun i hi => by rw [← join];simp [hi]) (p := fun n => key < n) hu)
  have bound : g.steps ≤ Nat.log 2 db.length + 1 := by
    have e : mass (weights bs) = db.length := by
      rw [mass_weights,h.1,(List.mergeSort_perm db cmp).length_eq]
    apply Nat.le_trans sc
    unfold f
    rw [e]
  simp only [payload, grouped,List.flatMap_assoc] at l u
  exact ⟨l,m,u,bound,pieces_bound key _⟩

theorem exact_bin (tag : Entry → ℕ) (db : List Entry) (key : ℕ) :
    let bs := bins tag db
    bs.Pairwise (fun a b => a.1 < b.1) ∧
    (ErrataBuckets.splitAt bs key).equal.toList.flatMap (fun i => contentsOf bs i.1) =
      contentsOf bs key := by
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp];intros;omega)
      (by simp [cmp];intros;omega) db
    simpa only [cmp,decide_eq_true_eq] using h
  let bs := bins tag db
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  have hp : (weights bs).Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_map.mpr h.2.1
  have pos : ∀ i ∈ weights bs, 0 < i.2 := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (h.2.2 b hb).1
  let f := Nat.log 2 (mass (weights bs)) + 1
  let g := DynApproxIdx.Main.ErrataBuckets.splitAt bs key
  obtain ⟨ec,sc⟩ := build_exact f (weights bs) pos (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) key
  obtain ⟨join,hl,hm,hu⟩ := route_correct key (build f (weights bs)) (ec.symm ▸ hp)
  rw [ec] at join
  change payload g.lower ++ g.equal.toList ++ payload g.upper = weights bs at join

  refine ⟨h.2.1, ?_⟩
  change g.equal.toList.flatMap (fun i => contentsOf bs i.1) = contentsOf bs key
  change ∀ i ∈ g.equal.toList, i.1 = key at hm
  change ∀ i ∈ payload g.lower, i.1 < key at hl
  change ∀ i ∈ payload g.upper, key < i.1 at hu
  cases hc : g.equal with
  | some i =>
    have e := hm i (by simp [hc])
    simp [e]
  | none =>
    have absent : ∀ b ∈ bs, key ≠ b.1 := by
      intro b hb eq
      have mem : (b.1,b.2.length) ∈ weights bs := List.mem_map.mpr ⟨b,hb,rfl⟩
      rw [← join,hc] at mem
      simp only [Option.toList_none,List.append_nil,List.mem_append] at mem
      rcases mem with hlt | hgt
      · exact (Nat.ne_of_lt (hl _ hlt)) eq.symm
      · exact (Nat.ne_of_lt (hu _ hgt)) eq
    have empty (xs : List Bucket) (hx : ∀ b ∈ xs, key ≠ b.1) : contentsOf xs key = [] := by
      induction xs with
      | nil => rfl
      | cons b xs ih =>
        have ne := hx b (by simp)
        obtain ⟨j,ys⟩ := b
        simpa [contentsOf,List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using
          ih (fun c h => hx c (by simp [h]))
    simp [empty bs absent]
end DynApproxIdx.Main.StaticErrataOracleIndex

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting S2 EqualDepth
theorem concrete_layout (edit : Bool) : EqLayoutSpec edit (concreteHooks edit) := by
  intro k p xs
  let r := MajorityReference.heavy (xs.map Prod.snd)
  have h := exact_bin (fun x => lcp r x.2) xs (lcp r p)
  exact eqLayoutS1 edit k p xs h.1 h.2

theorem concrete_layer (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary) :
    LayerOutput edit k r p corpus db (labelsK edit (concreteHooks edit) k (entries corpus db))
      (emitK edit (concreteHooks edit) k p (entries corpus db)) :=
  emit_layer bucket_partition_local edit (concreteHooks edit) rfl rfl (concrete_layout edit) k r p corpus db
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.MajorityReference
open ErrataDivergence ErrataBuckets WeightedGroups

theorem zero_mass (c : ℕ) (r : Word) (ks : List Word) :
    (ks.filter fun w => lcp (c::r) w = 0).length + (child c ks).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons w ks ih =>
    unfold child at ih ⊢
    cases w with
    | nil => simp [lcp]; omega
    | cons x xs =>
      by_cases h : c = x
      · subst x
        simp [lcp, Nat.one_add]
        omega
      · simp [lcp,h]; omega

theorem next_mass (c : ℕ) (r : Word) (ks : List Word) (d : ℕ) :
    (ks.filter fun w => lcp (c::r) w = d + 1).length =
      ((child c ks).filter fun w => lcp r w = d).length := by
  induction ks with
  | nil => rfl
  | cons w ks ih =>
    unfold child at ih ⊢
    cases w with
    | nil => simp [lcp,ih]
    | cons x xs =>
      by_cases h : c = x
      · subst x
        by_cases he : lcp r xs = d <;> simp [lcp,Nat.one_add,he,ih]
      · simp [lcp,h,ih]

theorem path_bin_strict (f : ℕ) (ks : List Word) (d : ℕ)
    (hd : d < (path f ks).length) :
    2 * (ks.filter fun w => lcp (path f ks) w = d).length < ks.length := by
  induction f generalizing ks d with
  | zero => simp [path] at hd
  | succ f ih =>
    cases hc : choose ks with
    | none => simp [path,hc] at hd
    | some c =>
      simp only [path,hc,List.length_cons] at hd ⊢
      cases d with
      | zero =>
        unfold choose at hc
        have hm := List.find?_some hc
        have hpos : ks.length < 2 * (child c ks).length := of_decide_eq_true hm
        have := zero_mass c (path f (child c ks)) ks
        omega
      | succ d =>
        rw [next_mass]
        exact lt_of_lt_of_le (ih _ _ (Nat.lt_of_succ_lt_succ hd)) (List.length_filterMap_le _ _)

theorem bucket_count_le (p : Entry → Bool) (bs : List Bucket) (b : Bucket)
    (hb : b ∈ bs) (ok : ∀ e ∈ b.2, p e = true) :
    b.2.length ≤ ((bs.flatMap Prod.snd).filter p).length := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append]
    rcases List.mem_cons.mp hb with rfl|h
    · rw [List.filter_eq_self.mpr ok]; omega
    · exact le_trans (ih h) (Nat.le_add_left _ _)

theorem s3b_bin_half (db : List Entry) :
    let r := heavy (db.map Prod.snd)
    let bs := bins (fun x => lcp r x.2) db
    ∀ i ∈ weights bs, i.1 < r.length → 2 * i.2 ≤ mass (weights bs) := by
  intro r bs i hi hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  let tag := fun x : Entry => lcp r x.2
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega)
      (by simp [cmp]; intros; omega) db
    simpa only [cmp, decide_eq_true_eq] using h
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  let p := fun x : Entry => decide (tag x = b.1)
  have hle := bucket_count_le p bs b hb (fun e he => decide_eq_true ((h.2.2 b hb).2 e he))
  rw [h.1, ((List.mergeSort_perm db cmp).filter p).length_eq] at hle
  rw [mass_weights, h.1, (List.mergeSort_perm db cmp).length_eq]
  have hm : 2 * ((db.map Prod.snd).filter fun w => lcp r w = b.1).length <
      (db.map Prod.snd).length := path_bin_strict _ _ _ hd
  rw [List.filter_map,List.length_map,List.length_map] at hm
  exact le_trans (Nat.mul_le_mul_left 2 hle) hm.le

end DynApproxIdx.Main.MajorityReference
namespace DynApproxIdx.Main.ErrataCosts
open PairedResources

theorem s3b_bud_zero (a d : ℕ) : s3b_bud a d 0 = 1 := by simp [s3b_bud]

theorem s3b_bud_pos {a : ℕ} (ha : 0 < a) (d k : ℕ) : 0 < s3b_bud a d k :=
  Nat.mul_pos (Nat.pow_pos ha) (Nat.choose_pos (by omega))

theorem s3b_bud_mono (a : ℕ) {d e : ℕ} (h : d ≤ e) (k : ℕ) : s3b_bud a d k ≤ s3b_bud a e k :=
  Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega))

theorem s3b_bud_step (a d k : ℕ) :
    s3b_bud a (d+1) (k+1) = a * s3b_bud a (d+3) k + s3b_bud a d (k+1) := by
  unfold s3b_bud
  rw [show d+1+3*(k+1) = (d+3*(k+1)).succ by omega, Nat.choose_succ_succ,
    Nat.mul_add, show d+3+3*k = d+3*(k+1) by omega, Nat.pow_succ, Nat.mul_comm (a^k) a,
    Nat.mul_assoc]

theorem s3b_bud_unroll (a k f : ℕ) : ∀ i, i ≤ f →
    s3b_bud a f (k+1) =
      a * ∑ j ∈ Finset.range i, s3b_bud a (f - j + 2) k + s3b_bud a (f - i) (k+1) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := s3b_bud_step a (f - i - 1) k
    have e1 : f - i - 1 + 1 = f - i := by omega
    have e2 : f - i - 1 + 3 = f - i + 2 := by omega
    have e3 : f - (i+1) = f - i - 1 := by omega
    rw [e1, e2] at h2
    rw [Finset.sum_range_succ, e3, h1, h2]
    ring

theorem s3b_tie_core (a f k i g : ℕ) (ha : 14 ≤ a) (hi : i ≤ f) (hg : g + max i 1 ≤ f)
    (T : ℕ → ℕ → ℕ) (hlow : ∀ d, T d k ≤ s3b_bud a d k)
    (htie : T g (k+1) ≤ s3b_bud a g (k+1))
    (s : ℕ → ℕ) (hs : ∀ j, j < i → s j ≤ 7 * T (f - j + 2) k)
    (leaf : ℕ) (hleaf : leaf ≤ 7 * T (f - i + 2) k) :
    ∑ j ∈ Finset.range i, s j + leaf + T g (k+1) ≤ s3b_bud a f (k+1) := by
  have hsum : ∑ j ∈ Finset.range i, s j ≤ 7 * ∑ j ∈ Finset.range i, s3b_bud a (f - j + 2) k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      (hs j (Finset.mem_range.mp hj)).trans (Nat.mul_le_mul_left 7 (hlow _))
  have hl' : leaf ≤ 7 * s3b_bud a (f - i + 2) k :=
    hleaf.trans (Nat.mul_le_mul_left 7 (hlow _))
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have e : f' + 1 - 0 + 2 = f' + 3 := by omega
    rw [e] at hl'
    have htie' : T g (k+1) ≤ s3b_bud a f' (k+1) :=
      htie.trans (s3b_bud_mono a (by omega) (k+1))
    have h7 : 7 * s3b_bud a (f'+3) k ≤ a * s3b_bud a (f'+3) k :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Finset.sum_range_zero, Nat.zero_add, s3b_bud_step]
    calc leaf + T g (k+1) ≤ 7 * s3b_bud a (f'+3) k + s3b_bud a f' (k+1) :=
          Nat.add_le_add hl' htie'
      _ ≤ a * s3b_bud a (f'+3) k + s3b_bud a f' (k+1) := Nat.add_le_add_right h7 _
  · set X := ∑ j ∈ Finset.range i, s3b_bud a (f - j + 2) k with hX
    have hu := s3b_bud_unroll a k f i hi
    have hterm : s3b_bud a (f - (i-1) + 2) k ≤ X :=
      Finset.single_le_sum (f := fun j => s3b_bud a (f - j + 2) k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : i - 1 < i))
    have hleafX : leaf ≤ 7 * X :=
      hl'.trans (Nat.mul_le_mul_left 7
        ((s3b_bud_mono a (by omega) k).trans hterm))
    have htie' : T g (k+1) ≤ s3b_bud a (f - i) (k+1) :=
      htie.trans (s3b_bud_mono a (by omega) (k+1))
    calc ∑ j ∈ Finset.range i, s j + leaf + T g (k+1)
        ≤ (7 * X + 7 * X) + s3b_bud a (f - i) (k+1) :=
          Nat.add_le_add (Nat.add_le_add hsum hleafX) htie'
      _ = 14 * X + s3b_bud a (f - i) (k+1) := by ring
      _ ≤ a * X + s3b_bud a (f - i) (k+1) := Nat.add_le_add_right (Nat.mul_le_mul_right X ha) _
      _ = s3b_bud a f (k+1) := hu.symm

theorem s3b_tie_closure (a : ℕ) (ha : 14 ≤ a) (T : ℕ → ℕ → ℕ)
    (h0 : ∀ d, T d 0 ≤ 1) (hz : ∀ k, T 0 (k+1) ≤ 1)
    (hrec : ∀ f k, 1 ≤ f → ∃ (i g : ℕ) (s : ℕ → ℕ) (leaf : ℕ), i ≤ f ∧ g + max i 1 ≤ f ∧
        (∀ j, j < i → s j ≤ 7 * T (f - j + 2) k) ∧ leaf ≤ 7 * T (f - i + 2) k ∧
        T f (k+1) ≤ ∑ j ∈ Finset.range i, s j + leaf + T g (k+1)) :
    ∀ k d, T d k ≤ s3b_bud a d k := by
  intro k
  induction k with
  | zero =>
    intro d
    rw [s3b_bud_zero]
    exact h0 d
  | succ k ih =>
    intro d
    refine Nat.strong_induction_on d ?_
    intro d ihd
    rcases Nat.eq_zero_or_pos d with h | hd
    · subst h
      exact (hz k).trans (s3b_bud_pos (by omega) 0 (k+1))
    · obtain ⟨i, g, s, leaf, hi, hg, hs, hl, hT⟩ := hrec d k hd
      have hgd : g < d := by omega
      exact hT.trans (s3b_tie_core a d k i g ha hi hg T ih (ihd g hgd) s hs leaf hl)

theorem s3b_choose_real (a n k : ℕ) (L : ℝ) (hn : (n:ℝ) ≤ 5 * L) :
    ((a^k * n.choose k : ℕ) : ℝ) ≤ F (5 * (a:ℝ)) L k := by
  have hu : (a:ℝ) * n ≤ 5 * (a:ℝ) * L := by
    calc (a:ℝ) * n ≤ (a:ℝ) * (5 * L) := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a)
      _ = 5 * (a:ℝ) * L := by ring
  unfold F
  push_cast
  calc (a:ℝ)^k * (n.choose k : ℝ) ≤ (a:ℝ)^k * ((n:ℝ)^k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div k n) (by positivity)
    _ = ((a:ℝ) * n)^k / (k.factorial : ℝ) := by rw [mul_pow, mul_div_assoc]
    _ ≤ (5 * (a:ℝ) * L)^k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu k) (by positivity)

theorem s3b_bud_F (a n N k : ℕ) (hn : n ≤ N) (hn2 : 2 ≤ N) (hk : k ≤ Nat.log 2 N) :
    ((s3b_bud a (Nat.log 2 n + 1) k : ℕ) : ℝ) ≤ F (5 * (a:ℝ)) (Real.logb 2 N) k := by
  have hL : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
    simpa using Real.natLog_le_logb N 2
  have h1 : 1 ≤ Nat.log 2 N :=
    (show 1 ≤ Nat.log 2 2 by decide).trans (Nat.log_mono_right (b := 2) hn2)
  have hlog := Nat.log_mono_right (b := 2) hn
  have hnat : Nat.log 2 n + 1 + 3*k ≤ 5 * Nat.log 2 N := by omega
  have hreal : ((Nat.log 2 n + 1 + 3*k : ℕ) : ℝ) ≤ 5 * (Nat.log 2 N : ℝ) := by
    exact_mod_cast hnat
  have hm : ((Nat.log 2 n + 1 + 3*k : ℕ) : ℝ) ≤ 5 * Real.logb 2 N := by linarith
  exact s3b_choose_real a _ k _ hm

end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

theorem s3b_route_decomp (T : ℕ → ℕ → ℕ) (lo hi : Piece → ℕ) (q k : ℕ) (all : List Item)
    (price : ∀ (p : Piece) (d : ℕ), (∀ i ∈ members p, i ∈ all) →
      mass (members p) < 2^(d+1) →
      lo p ≤ 3 * T (d+3) k ∧ hi p ≤ 3 * T (d+3) k)
    (hT : ∀ d, 1 ≤ T d k)
    (f : ℕ) (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2)
    (inside : ∀ i ∈ xs, i ∈ all) (h : mass xs < 2^f) :
    ∃ (i : ℕ) (s : ℕ → ℕ) (leaf : ℕ), i ≤ f ∧
      charges lo hi (route q (build f xs)) = ∑ j ∈ Finset.range i, s j + leaf ∧
      (∀ j, j < i → s j ≤ 7 * T (f - j + 2) k) ∧ leaf ≤ 7 * T (f - i + 2) k ∧
      (∀ t, (route q (build f xs)).equal = some t → t ∈ xs ∧ t.2 < 2^(f - i)) := by
  induction f generalizing xs with
  | zero =>
    refine ⟨0, fun _ => 0, 0, le_rfl, ?_, fun j hj => by omega, Nat.zero_le _, ?_⟩
    · simp [build, route, charges]
    · intro t ht
      simp [build, route] at ht
  | succ f ih =>
    by_cases he : xs = []
    · subst xs
      refine ⟨0, fun _ => 0, 0, Nat.zero_le _, ?_, fun j hj => by omega, Nat.zero_le _, ?_⟩
      · simp [build, split, route, charges]
      · intro t ht
        simp [build, split, route] at ht
    have hm : 0 < mass xs := by
      cases xs with
      | nil => contradiction
      | cons i xs =>
        have := hp i (by simp)
        simp [mass]
        omega
    obtain ⟨a,t,b,e,r,ha,hb⟩ := split_spec xs (mass xs/2) (by omega)
    have pa : ∀ i ∈ a, 0 < i.2 := fun i hi => hp i (by rw [r];simp [hi])
    have pb : ∀ i ∈ b, 0 < i.2 := fun i hi => hp i (by rw [r];simp [hi])
    have ia : ∀ i ∈ a, i ∈ all := fun i hi => inside i (by rw [r];simp [hi])
    have ib : ∀ i ∈ b, i ∈ all := fun i hi => inside i (by rw [r];simp [hi])
    have hu : mass a < 2^f ∧ mass b < 2^f := by rw [Nat.pow_succ] at h; omega
    have ea := (build_exact f a pa hu.1 q).1
    have eb := (build_exact f b pb hu.2 q).1
    have ea' : members (.sub (build f a)) = a := ea
    have eb' : members (.sub (build f b)) = b := eb
    have ax := price (.sub (build f a)) f (by rw [ea'];exact ia) (by rw [ea'];omega)
    have bx := price (.sub (build f b)) f (by rw [eb'];exact ib) (by rw [eb'];omega)
    have tx := price (.one t) f (by intro i hi; simp [members] at hi; subst i; apply inside;rw [r];simp)
      (by rw [r] at h; simp [members,mass] at h ⊢;omega)
    have tmem : t ∈ xs := by rw [r]; simp
    have hbuild : build (f+1) xs = Tree.node (build f a) t (build f b) := by
      simp only [build, e]
    have hT3 := hT (f+3)
    rw [hbuild]
    by_cases hq1 : q < t.1
    · 
      have hr : route q (Tree.node (build f a) t (build f b)) =
          ⟨(route q (build f a)).lower, (route q (build f a)).equal,
            (route q (build f a)).upper ++ [.one t, .sub (build f b)],
            (route q (build f a)).steps + 1⟩ := by
        simp [route, hq1]
      have hcg : charges lo hi (route q (Tree.node (build f a) t (build f b))) =
          charges lo hi (route q (build f a)) + (1 + hi (.one t) + hi (.sub (build f b))) := by
        rw [hr]
        simp only [charges, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil]
        omega
      obtain ⟨i', s', leaf', hi', hch, hs', hl', heq'⟩ := ih a pa ia hu.1
      refine ⟨i'+1, fun j => if j = 0 then 1 + hi (.one t) + hi (.sub (build f b)) else s' (j-1),
        leaf', by omega, ?_, ?_, ?_, ?_⟩
      · rw [hcg, hch, Finset.sum_range_succ']
        simp
        try omega
      · intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          dsimp only
          rw [if_pos rfl]
          have e1 : f + 1 - 0 + 2 = f + 3 := by omega
          rw [e1]
          omega
        · dsimp only
          rw [if_neg hj0]
          have e1 : f + 1 - j + 2 = f - (j-1) + 2 := by omega
          rw [e1]
          exact hs' (j-1) (by omega)
      · have e1 : f + 1 - (i'+1) + 2 = f - i' + 2 := by omega
        rw [e1]
        exact hl'
      · intro t' ht'
        rw [hr] at ht'
        obtain ⟨m1, m2⟩ := heq' t' ht'
        refine ⟨by rw [r]; simp [m1], ?_⟩
        have e1 : f + 1 - (i'+1) = f - i' := by omega
        rw [e1]
        exact m2
    · by_cases hq2 : t.1 < q
      · 
        have hr : route q (Tree.node (build f a) t (build f b)) =
            ⟨[.sub (build f a), .one t] ++ (route q (build f b)).lower,
              (route q (build f b)).equal, (route q (build f b)).upper,
              (route q (build f b)).steps + 1⟩ := by
          simp [route, hq1, hq2]
        have hcg : charges lo hi (route q (Tree.node (build f a) t (build f b))) =
            charges lo hi (route q (build f b)) + (1 + lo (.sub (build f a)) + lo (.one t)) := by
          rw [hr]
          simp only [charges, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil]
          omega
        obtain ⟨i', s', leaf', hi', hch, hs', hl', heq'⟩ := ih b pb ib hu.2
        refine ⟨i'+1, fun j => if j = 0 then 1 + lo (.sub (build f a)) + lo (.one t) else s' (j-1),
          leaf', by omega, ?_, ?_, ?_, ?_⟩
        · rw [hcg, hch, Finset.sum_range_succ']
          simp
          try omega
        · intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            dsimp only
            rw [if_pos rfl]
            have e1 : f + 1 - 0 + 2 = f + 3 := by omega
            rw [e1]
            omega
          · dsimp only
            rw [if_neg hj0]
            have e1 : f + 1 - j + 2 = f - (j-1) + 2 := by omega
            rw [e1]
            exact hs' (j-1) (by omega)
        · have e1 : f + 1 - (i'+1) + 2 = f - i' + 2 := by omega
          rw [e1]
          exact hl'
        · intro t' ht'
          rw [hr] at ht'
          obtain ⟨m1, m2⟩ := heq' t' ht'
          refine ⟨by rw [r]; simp [m1], ?_⟩
          have e1 : f + 1 - (i'+1) = f - i' := by omega
          rw [e1]
          exact m2
      · 
        have hq : q = t.1 := by omega
        have hr : route q (Tree.node (build f a) t (build f b)) =
            ⟨[.sub (build f a)], some t, [.sub (build f b)], 1⟩ := by
          simp [route, hq1, hq2]
        refine ⟨0, fun _ => 0, 1 + lo (.sub (build f a)) + hi (.sub (build f b)), Nat.zero_le _,
          ?_, fun j hj => by omega, ?_, ?_⟩
        · rw [hr]
          simp only [charges, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
            Finset.sum_range_zero]
          omega
        · have e1 : f + 1 - 0 + 2 = f + 3 := by omega
          rw [e1]
          omega
        · intro t' ht'
          rw [hr] at ht'
          have ht'' : t = t' := by simpa using ht'
          subst ht''
          refine ⟨tmem, ?_⟩
          have e1 : f + 1 - 0 = f + 1 := by omega
          rw [e1]
          rw [r] at h
          simp [mass] at h
          omega

theorem s3b_charge_tie (a : ℕ) (ha : 14 ≤ a) (lo hi : Piece → ℕ) (eqc q k : ℕ)
    (all : List Item)
    (price : ∀ (p : Piece) (d : ℕ), (∀ i ∈ members p, i ∈ all) →
      mass (members p) < 2^(d+1) →
      lo p ≤ 3 * ErrataCosts.s3b_bud a (d+3) k ∧ hi p ≤ 3 * ErrataCosts.s3b_bud a (d+3) k)
    (f : ℕ) (hf : 1 ≤ f) (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2)
    (inside : ∀ i ∈ xs, i ∈ all) (h : mass xs < 2^f)
    (half : ∀ t ∈ xs, 2 * t.2 ≤ mass xs)
    (hnone : (route q (build f xs)).equal = none → eqc = 0)
    (hsome : ∀ t, (route q (build f xs)).equal = some t →
      eqc ≤ ErrataCosts.s3b_bud a (Nat.log 2 t.2 + 1) (k+1)) :
    charges lo hi (route q (build f xs)) + eqc ≤ ErrataCosts.s3b_bud a f (k+1) := by
  obtain ⟨i, s, leaf, hi', hch, hs, hl, heq⟩ :=
    s3b_route_decomp (ErrataCosts.s3b_bud a) lo hi q k all price
      (fun d => ErrataCosts.s3b_bud_pos (by omega) d k) f xs hp inside h
  rw [hch]
  cases hE : (route q (build f xs)).equal with
  | none =>
    have h0 := hnone hE
    have core := ErrataCosts.s3b_tie_core a f k i 0 ha hi' (by omega)
      (ErrataCosts.s3b_bud a) (fun d => le_rfl) le_rfl s hs leaf hl
    omega
  | some t =>
    obtain ⟨htx, htw⟩ := heq t hE
    have hw := hsome t hE
    have hpos := hp t htx
    have hglt : Nat.log 2 t.2 < f - i := Nat.log_lt_of_lt_pow (by omega) htw
    have hg : Nat.log 2 t.2 + 1 + max i 1 ≤ f := by
      rcases Nat.eq_zero_or_pos i with h0 | hipos
      · subst h0
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have h2 := half t htx
        have h3 : t.2 < 2^f' := by
          rw [Nat.pow_succ] at h
          omega
        have h4 := Nat.log_lt_of_lt_pow (by omega) h3
        omega
      · omega
    have core := ErrataCosts.s3b_tie_core a f k i (Nat.log 2 t.2 + 1) ha hi' hg
      (ErrataCosts.s3b_bud a) (fun d => le_rfl) le_rfl s hs leaf hl
    omega

end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting WeightedGroups S2 EqualDepth

theorem trie_origin (L : List ℕ) (id : ℕ) (n : ℕ) (xs : List Entry)
    (h : id ∈ layL L n xs) : id ∈ xs.map Prod.fst := by
  have emp (ys : List Entry) (hm : id ∈ (emptyRows ys).map Prod.fst) : id ∈ ys.map Prod.fst := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨a,List.mem_of_mem_filter ha,rfl⟩
  induction n generalizing xs with
  | zero => exact emp xs (by simpa [layL] using h)
  | succ n ih =>
    rw [layL,List.mem_append] at h
    rcases h with he|hc
    · exact emp xs he
    obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (ih _ hm)
    obtain ⟨⟨i,w⟩,hi,hs⟩ := List.mem_filterMap.mp he
    refine List.mem_map.mpr ⟨(i,w),hi,?_⟩
    cases w with
    | nil => simp at hs
    | cons z zs =>
      by_cases hz : z = c
      · have eq : (i,zs) = e := by simpa [hz] using hs
        rw [← eq]
      · simp [hz] at hs

theorem lookup_origin (bs : List Bucket) (q : ℕ) (x : Entry)
    (h : x ∈ contentsOf bs q) : x ∈ bs.flatMap Prod.snd := by
  induction bs with
  | nil => simp [contentsOf] at h
  | cons b bs ih =>
    obtain ⟨j,ys⟩ := b
    rw [List.flatMap_cons,List.mem_append]
    by_cases eq : q = j
    · left; simpa [contentsOf,eq] using h
    · right; apply ih
      simpa [contentsOf,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using h

theorem region_origin (K : Kids) (id : ℕ) (t : Tree)
    (h : id ∈ region K t) : ∃ ys, id ∈ K.blk ys := by
  induction t with
  | empty => simp [region] at h
  | node a x b ia ib =>
    simp only [region,List.mem_append] at h
    rcases h with (((h|h)|h)|h)|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    · exact ia h
    · exact ib h

theorem labels_origin (edit : Bool) (k id : ℕ) (xs : List Entry)
    (h : id ∈ labelsK edit (concreteHooks edit) k xs) : id ∈ xs.map Prod.fst := by
  induction k generalizing xs with
  | zero =>
    change id ∈ (sortRows xs).map Prod.fst at h
    exact ((sortRows_perm xs).map Prod.fst).mem_iff.mp h
  | succ k ih =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let tag := fun x : Entry => lcp r x.2
    let bs := bins tag xs
    let cmp := fun a b : Entry => decide (tag a ≤ tag b)
    have sort : (xs.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
      have hh := List.pairwise_mergeSort (le := cmp)
        (by simp [cmp];intros;omega) (by simp [cmp];intros;omega) xs
      simpa only [cmp,decide_eq_true_eq] using hh
    have flat : bs.flatMap Prod.snd = xs.mergeSort cmp := (gather_spec tag _ sort).1
    have orig (x : Entry) (hx : x ∈ bs.flatMap Prod.snd) : x ∈ xs :=
      (List.mergeSort_perm xs cmp).mem_iff.mp (flat ▸ hx)
    have group (ys : List Item) (hg : id ∈ (grouped bs ys).map Prod.fst) : id ∈ xs.map Prod.fst := by
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hg
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
      exact List.mem_map.mpr ⟨x,orig x (lookup_origin bs i.1 x hi),eq⟩
    simp only [labelsK, labelsCore, List.mem_append] at h
    rcases h with (ht|he)|hr
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp ht
      exact List.mem_map.mpr ⟨x,orig x hx,eq⟩
    · change id ∈ bs.flatMap bucketLab at he
      obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp he
      have mem := trie_origin _ id _ _ hh
      obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact List.mem_map.mpr ⟨x,orig x (List.mem_flatMap.mpr ⟨b,hb,hx⟩),eq⟩
    · obtain ⟨ys,hy⟩ := region_origin _ id _ hr
      rcases List.mem_append.mp hy with lo|up
      · obtain ⟨x,hx,eq⟩ := List.mem_map.mp (ih (expand edit r (grouped bs ys)) lo)
        obtain ⟨e,he,hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx'
        exact group ys (List.mem_map.mpr ⟨e,he,eq⟩)
      · exact group ys (ih _ up)

theorem terminal_origin (edit : Bool) (k : ℕ) (corpus : Corpus) (db : Dictionary) :
    ∀ id ∈ labelsK edit (concreteHooks edit) k (entries corpus db), ∃ h, (id,h) ∈ db := by
  intro id hi
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (labels_origin edit k id _ hi)
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp he
  change i = id at eq
  exact ⟨j,eq ▸ hij⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth

theorem rest_cons (x : ℕ) (r : Word) (ks : List Word) :
    rest (x::r) ks = rest r (child x ks) := by
  induction ks with
  | nil => rfl
  | cons w ks ih =>
    unfold rest child at ih ⊢
    simp only [List.length_cons] at ih
    cases w with
    | nil => simp [lcp,ih]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        by_cases h' : lcp r ys = r.length <;> simp [lcp,Nat.one_add,h',ih]
      · simp [lcp,h,ih]

theorem height_le (ks : List Word) : ∀ w ∈ ks, List.length w ≤ height ks := by
  induction ks with
  | nil => simp
  | cons w ks ih =>
    intro y hy
    rw [show height (w::ks) = max w.length (height ks) by rfl]
    rcases List.mem_cons.mp hy with rfl | h
    · exact le_max_left _ _
    · exact (ih _ h).trans (le_max_right _ _)

theorem child_mem (ks : List Word) (x : ℕ) (w : Word) :
    w ∈ child x ks ↔ x::w ∈ ks := by
  induction ks with
  | nil => simp [child]
  | cons s ks ih =>
    unfold child at ih ⊢
    cases s with
    | nil => simp [ih]
    | cons y ys =>
      by_cases h : x = y
      · subst y; simp [ih]
      · simp [h,ih]

theorem child_count (ks : List Word) (x : ℕ) :
    (child x ks).length = (ks.filter fun w => w.head? = some x).length := by
  induction ks with
  | nil => rfl
  | cons s ks ih =>
    unfold child at ih ⊢
    cases s with
    | nil => simp [ih]
    | cons y ys =>
      by_cases h : x = y
      · subst y; simp [ih]
      · simp [h,Ne.symm h,ih]

theorem stop_balance (ks : List Word) (hc : choose ks = none) (x : ℕ) :
    2 * (child x ks).length ≤ ks.length := by
  by_cases he : child x ks = []
  · simp [he]
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ he
  have hx : x ∈ ks.filterMap List.head? := List.mem_filterMap.mpr ⟨x::w,(child_mem _ _ _).mp hw,rfl⟩
  unfold choose at hc
  have := List.find?_eq_none.mp hc x hx
  simpa using this

theorem stopped (f : ℕ) (ks : List Word) (hs : ∀ w ∈ ks, List.length w ≤ f) :
    choose (rest (path f ks) ks) = none := by
  have hr (ws : List Word) : rest [] ws = ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih => unfold rest at ih ⊢; simp [lcp]
  induction f generalizing ks with
  | zero =>
    rw [path,hr]
    unfold choose
    apply List.find?_eq_none.mpr
    intro x hx
    obtain ⟨w,hw,hw'⟩ := List.mem_filterMap.mp hx
    have := hs w hw
    cases w <;> simp_all
  | succ f ih =>
    cases hc : choose ks with
    | none => simp only [path,hc,hr]
    | some x =>
      simp only [path,hc,rest_cons]
      apply ih
      intro w hw
      exact Nat.le_of_succ_le_succ (hs _ ((child_mem _ _ _).mp hw))

theorem rest_perm (db : List Entry) :
    ((terminalRows db).map Prod.snd).Perm (rest (heavy (db.map Prod.snd)) (db.map Prod.snd)) := by
  let r := heavy (db.map Prod.snd)
  let f := fun e : Entry => lcp r e.2
  have h := (bucket_partition_local f db r.length).2.1
  rw [(exact_bin f db r.length).2] at h
  unfold terminalRows dropRows rest
  rw [List.filter_map, List.map_map,List.map_map]
  exact h.map (fun e => e.2.drop r.length)

theorem terminal_balance (db : List Entry) (x : ℕ) :
    2 * ((terminalRows db).filter fun e => tag e = x+1).length ≤ (terminalRows db).length := by
  have h := rest_perm db
  let ks := db.map Prod.snd
  have hb := stop_balance _ (stopped (height ks) ks (height_le ks)) x
  rw [child_count] at hb
  have he (e : Entry) : decide (tag e = x+1) = decide (e.2.head? = some x) := by
    rcases e with ⟨i,_|⟨y,ys⟩⟩ <;> simp [tag]
  simp only [he]
  have h' := (h.filter (fun w => decide (w.head? = some x))).length_eq
  rw [List.filter_map,List.length_map] at h'
  have hh := h.length_eq
  rw [List.length_map] at hh
  rw [hh]
  exact (congrArg (2 * ·) h').trans_le hb

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth S2b

theorem miss_exact (edit : Bool) (k id x : ℕ) (p : Word) (rows : List Entry)
    (hne : ∀ e ∈ rows, tag e ≠ x+1) :
    ((misses edit x p rows).map (eval edit k id)).sum =
      tally id (score edit (k+1) (x::p)) rows := by
  induction rows with
  | nil => cases edit <;> simp [misses,eval,peel,tally]
  | cons e es ih =>
    have hh := hne e (by simp)
    specialize ih (fun e h => hne e (List.mem_cons_of_mem _ h))
    rcases e with ⟨i,w⟩
    cases w with
    | nil =>
      cases edit <;> simp only [misses,eval,score,if_true,Bool.false_eq_true,if_false,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,peel,List.filterMap_cons,
        tally_cons,reports_succ_nil,hits_row_nil] at ih ⊢ <;>
        by_cases hi : i = id <;> simp [hi,tally_cons,score,reports_succ_nil,hits_row_nil] at ih ⊢ <;> omega
    | cons y ys =>
      have hxy : x ≠ y := by simp [tag] at hh; exact Ne.symm hh
      cases edit <;> simp only [misses,eval,score,if_true,Bool.false_eq_true,if_false,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,peel,List.filterMap_cons,
        tally_cons,reports_succ_ne hxy,hits_ne_succ hxy] at ih ⊢ <;>
        by_cases hi : i = id <;> simp [hi,tally_cons,score,reports_succ_ne hxy,hits_ne_succ hxy] at ih ⊢ <;> omega

theorem match_exact (edit : Bool) (k id x : ℕ) (p : Word) (rows : List Entry)
    (heq : ∀ e ∈ rows, tag e = x+1) :
    tally id (score edit k p) (peel rows) = tally id (score edit k (x::p)) rows := by
  induction rows with
  | nil => rfl
  | cons e es ih =>
    have hh := heq e (by simp)
    specialize ih (fun e h => heq e (List.mem_cons_of_mem _ h))
    rcases e with ⟨i,_|⟨y,ys⟩⟩
    · simp [tag] at hh
    · simp [tag] at hh
      subst y
      rw [show peel ((i,x::ys)::es) = (i,ys)::peel es by simp [peel]]
      rw [tally_cons,tally_cons,ih]
      simp [score,reports_cons_same',hits_same]

theorem side_exact (edit : Bool) (k id x : ℕ) (p : Word) (bs : List Bucket) (ts : List Piece)
    (hne : ∀ e ∈ ts.flatMap (pieceRows bs), tag e ≠ x+1) :
    ((side edit x p bs ts).map (eval edit k id)).sum =
      tally id (score edit (k+1) (x::p)) (ts.flatMap (pieceRows bs)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons] at hne ⊢
    rw [show side edit x p bs (t::ts) =
      misses edit x p (pieceRows bs t) ++ side edit x p bs ts by rfl]
    rw [List.map_append,List.sum_append,tally_app,
      miss_exact edit k id x p _ (fun e he => hne e (List.mem_append_left _ he)),
      ih (fun e he => hne e (List.mem_append_right _ he))]

theorem split_tally (id x : ℕ) (f : Word → ℕ) (rows : List Entry) :
    tally id f (rows.filter fun e => tag e < x+1) +
    tally id f (rows.filter fun e => x+1 < tag e) +
    tally id f (rows.filter fun e => tag e = x+1) = tally id f rows := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    rcases lt_trichotomy (tag e) (x+1) with h|h|h
    · simp only [List.filter_cons,decide_eq_true h,decide_eq_false (not_lt_of_ge h.le),
        decide_eq_false (ne_of_lt h),if_true,Bool.false_eq_true,if_false,tally_cons]
      omega
    · simp only [List.filter_cons,h,lt_self_iff_false,decide_false,decide_true,
        if_true,Bool.false_eq_true,if_false,tally_cons]
      omega
    · simp only [List.filter_cons,decide_eq_true h,decide_eq_false (not_lt_of_ge h.le),
        decide_eq_false (ne_of_gt h),if_true,Bool.false_eq_true,if_false,tally_cons]
      omega

theorem dispatch_exact (edit : Bool) (k id x : ℕ) (p : Word) (rows : List Entry) :
    ((dispatch edit x p rows).1.map (eval edit k id)).sum +
      eval edit (k+1) id (dispatch edit x p rows).2 =
      tally id (score edit (k+1) (x::p)) rows := by
  let bs := bins tag rows
  let g := ErrataBuckets.splitAt bs (x+1)
  obtain ⟨lo,mid,hi,_⟩ := bucket_partition_local tag rows (x+1)
  change ((side edit x p bs g.lower ++ side edit x p bs g.upper).map _).sum +
    tally id (score edit (k+1) p) (peel (middle bs g)) = _
  have hl : ∀ e ∈ g.lower.flatMap (pieceRows bs), tag e ≠ x+1 := by
    intro e he
    exact ne_of_lt (of_decide_eq_true (List.mem_filter.mp (lo.mem_iff.mp he)).2)
  have hh : ∀ e ∈ g.upper.flatMap (pieceRows bs), tag e ≠ x+1 := by
    intro e he
    exact ne_of_gt (of_decide_eq_true (List.mem_filter.mp (hi.mem_iff.mp he)).2)
  have hm : ∀ e ∈ middle bs g, tag e = x+1 := by
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp (mid.mem_iff.mp he)).2
  rw [List.map_append,List.sum_append,side_exact _ _ _ _ _ _ _ hl,side_exact _ _ _ _ _ _ _ hh,
    match_exact _ _ _ _ _ _ hm]
  exact (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (tally_perm' lo id _) (tally_perm' hi id _))
    (tally_perm' mid id _)).trans (split_tally id x _ rows)

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth S2b

theorem terminalSearch_exact (edit : Bool) (k id : ℕ) (p : Word) (rows : List Entry) :
    terminalSearch edit k id p rows = tally id (score edit (k+1) p) rows := by
  cases p with
  | nil =>
    rw [terminalSearch]
    apply tally_congr
    intro e _
    simp [score,reports_nil,hits_nil]
  | cons x xs => exact dispatch_exact _ _ _ _ _ _

theorem terminal_atQuery (edit : Bool) (k id : ℕ) (p : Word) (db : List Entry) :
    let r := heavy (db.map Prod.snd)
    let bs := bins (fun e => lcp r e.2) db
    let g := ErrataBuckets.splitAt bs (lcp r p)
    lcp r p = r.length →
    terminalSearch edit k id (p.drop r.length) (terminalRows db) =
      tally id (atQuery edit k r p) (middle bs g) := by
  intro r bs g h
  have he : middle bs g = contentsOf bs r.length := by
    unfold middle grouped g
    rw [h]
    exact (exact_bin _ _ _).2
  rw [he,terminalSearch_exact]
  change tally id _ (dropRows r.length (contentsOf bs r.length)) = _
  unfold dropRows
  rw [tally_dropRows]
  apply tally_congr
  intro e _
  simp only [score,atQuery,h,tied_eq',tiedHits_eq]

theorem mid_perm (rows : List Entry) (x : ℕ) :
    let bs := bins tag rows
    (middle bs (ErrataBuckets.splitAt bs (x+1))).Perm
      (rows.filter (fun e => tag e = x+1)) :=
  (bucket_partition_local tag rows (x+1)).2.1

theorem peel_le (rows : List Entry) : (peel rows).length ≤ rows.length :=
  List.length_filterMap_le _ _

theorem dispatch_half (edit : Bool) (db : List Entry) (x : ℕ) (p : Word) :
    2 * (dispatch edit x p (terminalRows db)).2.2.length ≤ (terminalRows db).length := by
  let rows := terminalRows db
  let bs := bins tag rows
  let g := ErrataBuckets.splitAt bs (x+1)
  have h := (peel_le (middle bs g)).trans_eq (mid_perm rows x).length_eq
  exact (Nat.mul_le_mul_left 2 h).trans (terminal_balance db x)

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts

theorem bins_info (rows : List Entry) :
    let bs := bins tag rows
    mass (weights bs) = rows.length ∧
    ∀ i ∈ weights bs, 0 < i.2 := by
  intro bs
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (rows.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) rows
    simpa only [cmp, decide_eq_true_eq] using h
  have h : bs.flatMap Prod.snd = rows.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  refine ⟨by rw [mass_weights,h.1,(List.mergeSort_perm rows cmp).length_eq],?_⟩
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  exact List.length_pos_iff.mpr (h.2.2 b hb).1

theorem group_mass (rows : List Entry) (xs : List Item)
    (inside : ∀ i ∈ xs, i ∈ weights (bins tag rows)) :
    (grouped (bins tag rows) xs).length = mass xs := by
  have hp := (exact_bin tag rows 0).1
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := ih (fun j hj => inside j (by simp [hj]))
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (inside i (by simp))
    simp only [grouped,mass,List.flatMap_cons,List.length_append,List.map_cons,
      List.sum_cons,lookup_good hp b hb] at h ⊢
    rw [h]

theorem price_bound (a k : ℕ) (edit : Bool) (x : ℕ) (p : Word) (rows : List Entry)
    (price : State → ℕ)
    (ih : ∀ (s : State) d, s.2.length < 2^(d+1) → price s ≤ s3b_bud a (d+3) k)
    (t : Piece) (d : ℕ) (inside : ∀ i ∈ members t, i ∈ weights (bins tag rows))
    (hm : mass (members t) < 2^(d+1)) :
    piecePrice edit x p rows price t ≤ 3 * s3b_bud a (d+3) k := by
  let ys := pieceRows (bins tag rows) t
  have hs : ys.length < 2^(d+1) := (group_mass rows _ inside).trans_lt hm
  have hp := (peel_le ys).trans_lt hs
  have h1 := ih (p,ys) d hs
  have h2 := ih (x::p,peel ys) d hp
  have h3 := ih (p,peel ys) d hp
  change ((misses edit x p ys).map price).sum ≤ _
  cases edit <;> simp [misses] <;> omega

theorem side_price (edit : Bool) (x : ℕ) (p : Word) (rows : List Entry) (price : State → ℕ)
    (ts : List Piece) :
    ((side edit x p (bins tag rows) ts).map price).sum =
      (ts.map (piecePrice edit x p rows price)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold side at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    rfl

theorem dispatch_charge (a k : ℕ) (ha : 14 ≤ a) (edit : Bool) (x : ℕ) (p : Word)
    (db : List Entry) (price same : State → ℕ)
    (ih : ∀ (s : State) d, s.2.length < 2^(d+1) → price s ≤ s3b_bud a (d+3) k)
    (skip : ∀ s, s.2 = [] → same s = 0)
    (ihsame : ∀ s, 2 * s.2.length ≤ (terminalRows db).length →
      same s ≤ s3b_bud a (Nat.log 2 s.2.length + 1) (k+1)) :
    let rows := terminalRows db
    let g := ErrataBuckets.splitAt (bins tag rows) (x+1)
    let z := dispatch edit x p rows
    g.steps + (z.1.map price).sum + same z.2 ≤ s3b_bud a (Nat.log 2 rows.length+1) (k+1) := by
  intro rows g z
  let ws := weights (bins tag rows)
  let f := Nat.log 2 (mass ws) + 1
  let cost := piecePrice edit x p rows price
  obtain ⟨mass_eq,pos⟩ := bins_info rows
  have hw : mass ws < 2^f := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hprice (t : Piece) (d : ℕ) (inside : ∀ i ∈ members t, i ∈ ws)
      (hm : mass (members t) < 2^(d+1)) :
      cost t ≤ 3 * s3b_bud a (d+3) k ∧ cost t ≤ 3 * s3b_bud a (d+3) k :=
    And.intro (price_bound a k edit x p rows price ih t d inside hm)
      (price_bound a k edit x p rows price ih t d inside hm)
  obtain ⟨i,s,leaf,hi,hch,hs,hl,heq⟩ :=
    s3b_route_decomp (s3b_bud a) cost cost (x+1) k ws hprice
      (fun d => s3b_bud_pos (by omega) d k) f ws pos (fun _ h => h) hw
  have hcost : g.steps + (z.1.map price).sum = charges cost cost g := by
    change g.steps + ((side edit x p (bins tag rows) g.lower ++ side edit x p (bins tag rows) g.upper).map price).sum = _
    rw [List.map_append,List.sum_append,side_price,side_price,← Nat.add_assoc]
    rfl
  have hf : Nat.log 2 rows.length + 1 = f := by unfold f ws; rw [mass_eq]
  change charges cost cost g = _ at hch
  rw [hcost,hch,hf]
  have shr : 2 * z.2.2.length ≤ rows.length := dispatch_half edit db x p
  have hfpos : 1 ≤ f := Nat.le_add_left _ _
  have hsmall : z.2.2.length < 2^(f-i) := by
    change (peel (middle (bins tag rows) g)).length < _
    apply lt_of_le_of_lt (peel_le _)
    unfold middle
    cases he : g.equal with
    | none => exact Nat.two_pow_pos _
    | some t =>
      obtain ⟨ht,hw'⟩ := heq t he
      rw [group_mass rows _ (by simpa using ht)]
      simpa [mass] using hw'
  by_cases hn : z.2.2 = []
  · have h0 := skip z.2 hn
    have core := s3b_tie_core a f k i 0 ha hi (by omega) (s3b_bud a)
      (fun _ => le_rfl) le_rfl s hs leaf hl
    omega
  have hp : 0 < z.2.2.length := List.length_pos_iff.mpr hn
  have hglt : Nat.log 2 z.2.2.length < f - i := Nat.log_lt_of_lt_pow (by omega) hsmall
  have hg : Nat.log 2 z.2.2.length + 1 + max i 1 ≤ f := by
    rcases Nat.eq_zero_or_pos i with h0|hpos
    · subst i
      obtain ⟨f',hfe⟩ : ∃ f', f = f'+1 := ⟨f-1,by omega⟩
      have hz : rows.length < 2^f := by rw [← mass_eq]; exact hw
      rw [hfe,Nat.pow_succ] at hz
      have hz' : z.2.2.length < 2^f' := by omega
      have := Nat.log_lt_of_lt_pow (by omega) hz'
      omega
    · omega
  have hs' := ihsame z.2 shr
  have core := s3b_tie_core a f k i (Nat.log 2 z.2.2.length+1) ha hi hg
    (s3b_bud a) (fun _ => le_rfl) le_rfl s hs leaf hl
  omega

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts

theorem allocation_short (a k : ℕ) (s : State) (d : ℕ) (hs : s.2.length < 2^(d+1)) :
    allocation a k s ≤ s3b_bud a (d+3) k := by
  unfold allocation
  split
  · exact Nat.zero_le _
  · rename_i h
    have hp : 0 < s.2.length := List.length_pos_iff.mpr h
    have hl := Nat.log_lt_of_lt_pow (by omega) hs
    apply s3b_bud_mono
    omega

theorem terminalCharge_le (a k : ℕ) (ha : 14 ≤ a) (edit : Bool) (x : ℕ) (p : Word) (db : List Entry) :
    terminalCharge a k edit x p db ≤ s3b_bud a (Nat.log 2 (terminalRows db).length + 1) (k+1) := by
  apply dispatch_charge a k ha edit x p db (allocation a k) (allocation a (k+1))
  · exact allocation_short a k
  · intro s h; simp [allocation,h]
  · intro s _
    unfold allocation
    split <;> simp

theorem terminalRows_le (db : List Entry) : (terminalRows db).length ≤ db.length := by
  let r := heavy (db.map Prod.snd)
  let f := fun e : Entry => lcp r e.2
  have h := (bucket_partition_local f db r.length).2.1
  rw [(exact_bin f db r.length).2] at h
  unfold terminalRows dropRows
  rw [List.length_map]
  exact h.length_eq.trans_le (List.length_filter_le _ _)

theorem terminalCharge_F (k N : ℕ) (edit : Bool) (x : ℕ) (p : Word) (db : List Entry)
    (hn : db.length ≤ N) (hn2 : 2 ≤ N) (hk : k+1 ≤ Nat.log 2 N) :
    (terminalCharge 14 k edit x p db : ℝ) ≤ PairedResources.F 70 (Real.logb 2 N) (k+1) := by
  have hc := terminalCharge_le 14 k le_rfl edit x p db
  have hb := s3b_bud_F 14 _ N (k+1) ((terminalRows_le db).trans hn) hn2 hk
  norm_num at hb
  exact (Nat.cast_le.mpr hc).trans hb

end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.PairedStaticRectangles
open DynApproxIdx.Main.StaticErrataOracleIndex.S2 DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

theorem solution :
  (∀ (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary),
    LayerOutput edit k r p corpus db (labelsK edit (concreteHooks edit) k (entries corpus db))
      (emitK edit (concreteHooks edit) k p (entries corpus db))) ∧
  (∀ (edit : Bool) (k : ℕ) (corpus : Corpus) (db : Dictionary),
    ∀ id ∈ labelsK edit (concreteHooks edit) k (entries corpus db), ∃ h, (id,h) ∈ db) ∧
  (∀ db : List Entry, let r := MajorityReference.heavy (db.map Prod.snd)
                      let bs := bins (fun x => lcp r x.2) db
                      ∀ i ∈ weights bs, i.1 < r.length → 2 * i.2 ≤ mass (weights bs)) ∧
  (∀ (edit : Bool) (k id : ℕ) (p : Word) (db : List Entry),
    let r := MajorityReference.heavy (db.map Prod.snd)
    let bs := bins (fun e => lcp r e.2) db
    let g := ErrataBuckets.splitAt bs (lcp r p)
    lcp r p = r.length →
    terminalSearch edit k id (p.drop r.length) (terminalRows db) =
      tally id (atQuery edit k r p) (middle bs g)) ∧
  (∀ (edit : Bool) (db : List Entry) (x : ℕ) (p : Word),
    2 * (NextLetter.dispatch edit x p (terminalRows db)).2.2.length ≤ (terminalRows db).length) ∧
  (∀ (k N : ℕ) (edit : Bool) (x : ℕ) (p : Word) (db : List Entry),
    db.length ≤ N → 2 ≤ N → k+1 ≤ Nat.log 2 N →
    (terminalCharge 14 k edit x p db : ℝ) ≤ PairedResources.F 70 (Real.logb 2 N) (k+1)) := by
  exact ⟨concrete_layer, terminal_origin, MajorityReference.s3b_bin_half,
    terminal_atQuery, dispatch_half, terminalCharge_F⟩
