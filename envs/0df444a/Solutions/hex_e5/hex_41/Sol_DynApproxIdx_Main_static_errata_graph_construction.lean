-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_graph_construction
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T12:59:04.110866+00:00
-- url     : https://prove2.me/submissions/184fff4e-7c43-4bd8-92ae-6cd70a60b17d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a8.hex_50.Thm_DynApproxIdx_Main_static_errata_node_and_finalization
set_option autoImplicit false

-- RouteBase
section
section Module12
set_option autoImplicit false
namespace DynApproxIdx.Main.MajorityReference
open ErrataDivergence
end DynApproxIdx.Main.MajorityReference
namespace DynApproxIdx.Main.ErrataBuckets
open ErrataDivergence WeightedGroups GroupRouting
end DynApproxIdx.Main.ErrataBuckets
namespace DynApproxIdx.Main.HammingDispatch
open ErrataDivergence
end DynApproxIdx.Main.HammingDispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open DynBrooks ErrataDivergence ErrataBuckets GreedyPrefix PairedStaticRectangles PairedResources
end DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix
namespace Hamming
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.HammingDispatch
open DynApproxIdx.Main PMEdits.Main HammingSumset729.Approximation
end Hamming
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles PairedResources GreedyPrefix
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence ErrataBuckets GreedyPrefix PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataBuckets ErrataDivergence GroupRouting
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles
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
end DynApproxIdx.Main.StaticRank
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups GroupRouting ErrataBuckets ErrataDivergence
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.WeightedGroups
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open WeightedGroups ErrataBuckets ErrataDivergence
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticRank
open GroupRouting WeightedGroups
end DynApproxIdx.Main.StaticRank
namespace DynApproxIdx.Main.StaticRank
open PairedStaticRectangles StaticErrataOracleIndex
end DynApproxIdx.Main.StaticRank
namespace DynApproxIdx.Main.StaticRank
open WeightedGroups GroupRouting ErrataBuckets PairedStaticRectangles StaticErrataOracleIndex
end DynApproxIdx.Main.StaticRank
namespace DynApproxIdx.Main.MachineLemmas
open DynBrooks
variable {w : ℕ}
theorem toNat_add_of_lt (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h
theorem toNat_sub_of_le (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ w = M at *
  have e : M - y.toNat + x.toNat = (x.toNat - y.toNat) + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem msb_false_of_lt (x : BitVec w) (h : x.toNat < 2 ^ (w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h
end DynApproxIdx.Main.MachineLemmas
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open PairedStaticRectangles WeightedGroups GroupRouting
end DynApproxIdx.Main.StaticErrataOracleIndex.S2
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting WeightedGroups PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.S2
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2
open ErrataBuckets ErrataDivergence GreedyPrefix GroupRouting WeightedGroups
  PairedStaticRectangles StaticRank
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
end DynApproxIdx.Main.StaticErrataOracleIndex.S2
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataDivergence
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataDivergence
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.S2
theorem sortRows_perm (xs : List Entry) : (sortRows xs).Perm xs :=
  List.mergeSort_perm xs _
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.S2
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting
open DynApproxIdx.Main.StaticErrataOracleIndex.S2
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles GroupRouting
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles GroupRouting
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
end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.ErrataCosts
end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.ErrataCosts
open PairedResources
end DynApproxIdx.Main.ErrataCosts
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
end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.ErrataCosts
open PairedResources
end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace EqualDepth
open ErrataBuckets ErrataDivergence GreedyPrefix
end EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr feed)
open DynApproxIdx.Main.ErrataDivergence (Word lcp)
section Machine
variable {w : ℕ}
theorem run_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (m n : ℕ) :
    run P corpus x (m + n) = run P corpus (run P corpus x n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _
theorem step_word (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : Instr)
    (h : P[x.pc]? = some (.word i)) :
    step P corpus x = DynBrooks.step (P.map underlying) (fun _ => 0) x := by
  simp [step, h]
theorem assign_mem_self (x : Config w) (a : ℕ) (v : BitVec w) : (x.assign a v).mem a = v := by
  simp [DynBrooks.Config.assign]
theorem assign_mem_ne (x : Config w) (a b : ℕ) (v : BitVec w) (h : b ≠ a) :
    (x.assign a v).mem b = x.mem b := by
  simp [DynBrooks.Config.assign, Function.update, h]
theorem Silent.add {P : OracleProgram} {corpus : Corpus} {x : Config w} {m n : ℕ}
    (hm : Silent P corpus x m) (hn : Silent P corpus (run P corpus x m) n) :
    Silent P corpus x (m + n) := by
  intro j hj
  by_cases hjm : j < m
  · exact hm j hjm
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
    rw [run_add]
    exact hn j' (by omega)
end Machine
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.ErrataDivergence (Word lcp)
namespace Layout
end Layout
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.MajorityReference
open DynApproxIdx.Main.ErrataDivergence (Word lcp)
end DynApproxIdx.Main.MajorityReference
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr feed)
open DynApproxIdx.Main.ErrataDivergence (Word lcp)
section Assembly
variable {w : ℕ}
end Assembly
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr feed)
open PairedStaticRectangles (Interval selected select In)
section Emit
variable {w : ℕ}
theorem s4b_step_sub (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.sub i j k))) :
    step P corpus x = x.assign i (x.mem j - x.mem k) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]
theorem s4b_step_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.add i j k))) :
    step P corpus x = x.assign i (x.mem j + x.mem k) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]
theorem s4b_step_load (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j : ℕ)
    (h : P[x.pc]? = some (.word (.load i j))) :
    step P corpus x = x.assign i (x.mem (x.mem j).toNat) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]
theorem s4b_step_jmp (P : OracleProgram) (corpus : Corpus) (x : Config w) (l : ℕ)
    (h : P[x.pc]? = some (.word (.jmp l))) :
    step P corpus x = { x with pc := l } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]
theorem s4b_step_bltz_taken (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = true) :
    step P corpus x = { x with pc := l } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]
theorem s4b_step_bltz_fall (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = false) :
    step P corpus x = { x with pc := x.pc + 1 } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]
theorem s4b_not_completed_at (P : OracleProgram) (z : Config w) (i : Instr)
    (hz : P[z.pc]? = some (.word i)) (hi : ∀ r, i ≠ .read r) : ¬ Completed P z := by
  rintro ⟨_, r, hr⟩
  rw [hz] at hr
  simp only [Option.some.injEq, Instruction.word.injEq] at hr
  exact hi r hr
theorem s4b_msb_sub_lt (a b : BitVec w) (hw : 1 ≤ w) (hab : a.toNat < b.toNat)
    (hb : b.toNat < 2 ^ (w - 1)) : (a - b).msb = true := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have h2 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  have ha := a.isLt
  simp only [Nat.add_sub_cancel] at hb
  have e : (a - b).toNat = 2 ^ (v + 1) - b.toNat + a.toNat := by
    rw [BitVec.toNat_sub]
    apply Nat.mod_eq_of_lt
    omega
  rw [BitVec.msb_eq_decide, e]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  omega
theorem s4b_msb_sub_ge (a b : BitVec w) (hba : b.toNat ≤ a.toNat)
    (ha : a.toNat < 2 ^ (w - 1)) : (a - b).msb = false := by
  apply MachineLemmas.msb_false_of_lt
  rw [MachineLemmas.toNat_sub_of_le a b hba]
  omega
end Emit
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr feed)
section Wire
variable {w : ℕ}
end Wire
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open PairedStaticRectangles (Interval selected select In)
open DynApproxIdx.Main.ErrataDivergence (Word)
section Decode
variable {w : ℕ}
end Decode
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence PairedStaticRectangles GroupRouting WeightedGroups S2 EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex.S2b
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config)
open ErrataDivergence (Word)
open S2 S2b
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
end Module12
end

-- BuildCore
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w : ℕ} {P : OracleProgram} {c : Corpus} {x y z : Config w} {i j k d b n t : ℕ}
theorem Span.seq (h : Span P c x y n) (g : Span P c y z t) : Span P c x z (n+t) := by
  refine ⟨?_,h.safe.add (by rw [h.ev];exact g.safe),g.out.trans h.out⟩
  rw [Nat.add_comm,Native.run_add,h.ev,g.ev]
theorem Span.zero : Span P c x x 0 := ⟨rfl,by intro j hj;omega,rfl⟩
theorem Span.one (ev : step P c x=y) (safe : ¬Completed P x) (out : y.output=x.output) :
    Span P c x y 1 := by
  refine ⟨ev,?_,out⟩
  intro i hi
  have : i=0 := by omega
  subst i;exact safe
structure Writes (x y : Config w) (d v : ℕ) (rest : List ℕ) : Prop where
  pc : y.pc=x.pc+1
  inp : y.input=rest
  val : (y.mem d).toNat=v
  same : ∀ j,j≠d → y.mem j=x.mem j
theorem put (val : BitVec w) (h : step P c x=x.assign d val) (safe : ¬Completed P x)
    (nv : val.toNat=n) :
    ∃ y,Span P c x y 1 ∧ Writes x y d n x.input :=
  ⟨_,Span.one h safe rfl,rfl,rfl,by rw [assign_mem_self,nv],fun j ne => assign_mem_ne _ _ _ _ ne⟩
theorem add (c : Corpus) (h : P[x.pc]?=some (.word (.add d i j)))
    (size : (x.mem i).toNat+(x.mem j).toNat=n) (hw : n<2^w) :
    ∃ y,Span P c x y 1 ∧ Writes x y d n x.input := by
  apply put _ (s4b_step_add _ _ _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp))
  rw [MachineLemmas.toNat_add_of_lt _ _ (by omega),size]
theorem sub (c : Corpus) (h : P[x.pc]?=some (.word (.sub d i j)))
    (size : (x.mem i).toNat=(x.mem j).toNat+n) :
    ∃ y,Span P c x y 1 ∧ Writes x y d n x.input := by
  apply put _ (s4b_step_sub _ _ _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp))
  rw [MachineLemmas.toNat_sub_of_le _ _ (by omega)];omega
theorem store (c : Corpus) (h : P[x.pc]?=some (.word (.store i j))) (ptr : (x.mem i).toNat=d)
    (val : (x.mem j).toNat=n) :
    ∃ y,Span P c x y 1 ∧ Writes x y d n x.input := by
  apply put (x.mem j) _ (s4b_not_completed_at _ _ _ h (by simp)) val
  rw [step_word _ _ _ _ h]
  simp [DynBrooks.step,List.getElem?_map,h,underlying,ptr]
theorem jump (c : Corpus) (h : P[x.pc]?=some (.word (.jmp b))) :
    Span P c x {x with pc:=b} 1 :=
  Span.one (s4b_step_jmp _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp)) rfl
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- BuildWrite
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w : ℕ} {P A T : OracleProgram} {c : Corpus} {x y z : Config w} {i j k d b n t : ℕ}
theorem At.left (h : At P b (A++T)) : At P b A := by
  intro i hi
  have e := h i (by simp;omega)
  rw [List.getElem_append_left hi] at e
  exact e
theorem At.right (h : At P b (A++T)) : At P (b+A.length) T := by
  intro i hi
  rw [Nat.add_assoc]
  have e := h (A.length+i) (by simp;omega)
  rw [List.getElem_append_right (by omega)] at e
  simpa using e
theorem At.hd {v : Instruction} (h : At P b (v::T)) : P[b]?=some v := h 0 (by simp)
theorem At.tail {v : Instruction} (h : At P b (v::T)) : At P (b+1) T := by
  intro i hi
  rw [show b+1+i=b+(i+1) by omega]
  exact h (i+1) (by simp;omega)
def emit (ptr unit : ℕ) : List ℕ → OracleProgram
  | [] => []
  | r::rs => .word (.store ptr r) :: .word (.add ptr ptr unit) :: emit ptr unit rs
def Cells (m : ℕ → BitVec w) (d : ℕ) (vs : List ℕ) :=
  ∀ i,(h : i<vs.length) → (m (d+i)).toNat=vs[i]
structure Written (ptr d : ℕ) (x y : Config w) (vs : List ℕ) : Prop where
  pc : y.pc=x.pc+2*vs.length
  inp : y.input=x.input
  data : Cells y.mem d vs
  endPtr : (y.mem ptr).toNat=d+vs.length
  keep : ∀ j,j≠ptr → (j<d ∨ d+vs.length≤j) → y.mem j=x.mem j
theorem emit_run (c : Corpus) {ptr unit : ℕ} {rs : List ℕ}
    (code : At P x.pc (emit ptr unit rs))
    (low : 128 ≤ d) (end' : d+rs.length<2^w) (p : ptr < 128) (u : unit<128) (ne : unit≠ptr)
    (src : ∀ r ∈ rs,r < 128 ∧ r ≠ ptr)
    (hd : (x.mem ptr).toNat=d) (inc : (x.mem unit).toNat=1) :
    ∃ y,Span P c x y (2*rs.length) ∧ Written ptr d x y (rs.map (fun r => (x.mem r).toNat)) := by
  induction rs generalizing d x with
  | nil => exact ⟨x,by simpa using (Span.zero (P:=P) (c:=c) (x:=x)),by simp,rfl,
      by simp [Cells],by simpa using hd,fun _ _ _ => rfl⟩
  | cons r rs ih =>
    rw [List.length_cons] at end' ⊢
    rw [emit] at code
    obtain ⟨y,e1,w1⟩ := store c code.hd hd (rfl : (x.mem r).toNat=(x.mem r).toNat)
    have p1 : (y.mem ptr).toNat=d := by rw [w1.same _ (by omega),hd]
    have u1 : (y.mem unit).toNat=1 := by rw [w1.same _ (by omega),inc]
    have step : P[y.pc]?=some (.word (.add ptr ptr unit)) := by rw [w1.pc];exact code.tail.hd
    obtain ⟨z,e2,w2⟩ := add c step (by rw [p1,u1] : (y.mem ptr).toNat+(y.mem unit).toNat=d+1)
      (by omega)
    have tail : At P z.pc (emit ptr unit rs) := by rw [w2.pc,w1.pc];exact code.tail.tail
    obtain ⟨t,e3,g⟩ := ih (x:=z) (d:=d+1) tail (by omega) (by omega)
      (fun j hj => src _ (by simp [hj])) w2.val (by rw [w2.same _ ne,u1])
    have eq : rs.map (fun i => (z.mem i).toNat) = rs.map (fun i => (x.mem i).toNat) := by
      apply List.map_congr_left
      intro j hj
      obtain ⟨small,diff⟩ := src j (by simp [hj])
      rw [w2.same _ diff,w1.same _ (by omega)]
    rw [eq] at g
    have sz := g.pc
    have fin := g.endPtr
    rw [List.length_map,w2.pc,w1.pc] at sz
    rw [List.length_map] at fin
    rw [show 2*(rs.length+1)=1+1+2*rs.length by omega,List.map_cons]
    refine ⟨t,(e1.seq e2).seq e3,by rw [List.length_cons,List.length_map];omega,
      g.inp.trans (w2.inp.trans w1.inp),?_,by rw [List.length_cons,List.length_map];omega,?_⟩
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,g.keep _ (by omega) (.inl (by omega)),w2.same _ (by omega)]
        exact w1.val
      | succ i =>
        rw [show d+i.succ=d+1+i by omega]
        exact g.data i (by rw [List.length_cons] at hi;omega)
    · intro j diff sep
      rw [List.length_cons,List.length_map] at sep
      exact (g.keep j diff (by rw [List.length_map];omega)).trans
        ((w2.same _ diff).trans (w1.same _ (by omega)))
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Guard
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w : ℕ} {P A T : OracleProgram} {c : Corpus} {x y z : Config w} {i j k d b n t : ℕ}
def guard (idx unit exit : ℕ) : OracleProgram :=
  [.word (.sub idx idx unit), .word (.bltz idx exit)]
theorem stop (c : Corpus) (code : At P x.pc (guard i j b)) (hw : 1≤w)
    (zero : (x.mem i).toNat=0) (inc : (x.mem j).toNat=1) (max : 1<2^(w-1)) :
    ∃ y,Span P c x y 2 ∧ y.pc=b ∧ y.input=x.input ∧ ∀ r,r≠i → y.mem r=x.mem r := by
  let u := x.assign i (x.mem i-x.mem j)
  have a : Span P c x u 1 := Span.one (s4b_step_sub _ _ _ _ _ _ code.hd)
    (s4b_not_completed_at _ _ _ code.hd (by simp)) rfl
  have pc : P[u.pc]?=some (.word (.bltz i b)) := code.tail.hd
  have sign : (u.mem i).msb=true := by
    unfold u;rw [assign_mem_self];exact s4b_msb_sub_lt _ _ hw (by omega) (by omega)
  have last : Span P c u {u with pc:=b} 1 :=
    Span.one (s4b_step_bltz_taken _ _ _ _ _ pc sign) (s4b_not_completed_at _ _ _ pc (by simp)) rfl
  exact ⟨_,a.seq last,rfl,rfl,fun r ne => assign_mem_ne _ _ _ _ ne⟩
theorem more (c : Corpus) (code : At P x.pc (guard i j b))
    (left : (x.mem i).toNat=n+1) (inc : (x.mem j).toNat=1) (small : n+1<2^(w-1)) :
    ∃ y,Span P c x y 2 ∧ y.pc=x.pc+2 ∧ y.input=x.input ∧ (y.mem i).toNat=n ∧
      ∀ r,r≠i → y.mem r=x.mem r := by
  let u := x.assign i (x.mem i-x.mem j)
  have a : Span P c x u 1 := Span.one (s4b_step_sub _ _ _ _ _ _ code.hd)
    (s4b_not_completed_at _ _ _ code.hd (by simp)) rfl
  have pc : P[u.pc]?=some (.word (.bltz i b)) := code.tail.hd
  have sign : (u.mem i).msb=false := by
    unfold u;rw [assign_mem_self];exact s4b_msb_sub_ge _ _ (by omega) (by omega)
  have last : Span P c u {u with pc:=u.pc+1} 1 :=
    Span.one (s4b_step_bltz_fall _ _ _ _ _ pc sign) (s4b_not_completed_at _ _ _ pc (by simp)) rfl
  refine ⟨_,a.seq last,rfl,rfl,?_,fun r ne => assign_mem_ne _ _ _ _ ne⟩
  change (u.mem i).toNat=n
  unfold u;rw [assign_mem_self,MachineLemmas.toNat_sub_of_le _ _ (by omega)];omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Width
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w : ℕ} {P : OracleProgram} {c : Corpus} {x y z : Config w} {j i d N a : ℕ}
theorem quarters (hw : 2 ≤ w) : 2^w=4*base w ∧ 2^(w-1)=2*base w := by
  obtain ⟨u,rfl⟩ : ∃u,w=u+2 := ⟨w-2,by omega⟩
  simp only [base,Nat.add_sub_cancel,show u+2-1=u+1 by omega]
  constructor <;> ring
theorem fit (n : 2≤N) (wide : 5*Nat.clog 2 (N+a+3) ≤ w) :
    2 ≤ w ∧ 128+6*N+a < base w := by
  have e : N+a+3 ≤ 2^Nat.clog 2 (N+a+3) := Nat.le_pow_clog (by decide) _
  have hw : 2 ≤ w := by
    by_contra! bad
    have hz : Nat.clog 2 (N+a+3)=0 := by omega
    rw [hz,pow_zero] at e;omega
  have pow : (N+a+3)^5 ≤ 2^w := by
    apply (Nat.pow_le_pow_left e 5).trans
    rw [←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) wide
  have lower : 625 ≤ (N+a+3)^4 :=
    Nat.pow_le_pow_left (show 5≤N+a+3 by omega) 4
  have le := Nat.mul_le_mul_right (N+a+3) lower
  rw [←pow_succ] at le
  have t := le.trans pow
  have := (quarters hw).1
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Stream
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native
variable {w s d p id i n : ℕ} {x : Config w} {P : OracleProgram}
theorem load (c : Corpus) (code : P[x.pc]?=some (.word (.load d i)))
    (ptr : (x.mem i).toNat=p) (value : (x.mem p).toNat=n) :
    ∃ y,Span P c x y 1 ∧ Writes x y d n x.input := by
  apply put _ (s4b_step_load _ _ _ _ _ code) (s4b_not_completed_at _ _ _ code (by simp))
  rw [ptr,value]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- HourBase
section
set_option autoImplicit false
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
end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth S2b
theorem peel_le (rows : List Entry) : (peel rows).length ≤ rows.length :=
  List.length_filterMap_le _ _
end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts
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
end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
namespace DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts
end DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
end

-- HourSearch
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem cut_left (db : List Entry) (p : Word) : cut db p ≤ (ref db).length := by
  unfold cut
  generalize ref db = r
  induction r generalizing p with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases p with
    | nil => simp [lcp]
    | cons y ys =>
      have := ih ys
      rw [lcp,List.length_cons]
      split <;> omega
theorem infos (tag : Entry → ℕ) (db : List Entry) :
    let bs := bins tag db
    mass (weights bs) = db.length ∧ good tag bs ∧
    ∀ i ∈ weights bs, 0 < i.2 := by
  intro bs
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) db
    simpa only [cmp,decide_eq_true_eq] using h
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  refine ⟨by rw [mass_weights,h.1,(List.mergeSort_perm db cmp).length_eq],h.2,?_⟩
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  exact List.length_pos_iff.mpr (h.2.2 b hb).1
theorem grouped_mass (bs : List Bucket) (hp : bs.Pairwise (fun a b => a.1 < b.1))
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
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem expand_size (edit : Bool) (r : Word) (xs : List Entry) :
    (expand edit r xs).length ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    have n : (dc edit r x.2).length ≤ 3 := by
      cases edit <;> simp only [dc,copies,HammingDispatch.corrected] <;>
        cases r.drop (lcp r x.2) <;> cases x.2.drop (lcp r x.2) <;> simp
    simp only [expand,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
end

-- LeafCode
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w r p : ℕ} {C : Corpus} {m z : Mem} {s : Seg} {D : Desc}
theorem Tape.frame (h : Tape w C m p D) (hf : ∀ i ≥ 128, z i = m i) : Tape w C z p D := by
  induction D generalizing p with
  | nil => exact ⟨h.1,h.2.1,(hf _ h.1).trans h.2.2⟩
  | cons a ds ih =>
    obtain ⟨hp,h1,h2,h3,h4,hg,ht⟩ := h
    exact ⟨hp,(hf _ hp).trans h1,(hf _ (by omega)).trans h2,(hf _ (by omega)).trans h3,
      (hf _ (by omega)).trans h4,hg,ih ht⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- Phase
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf
variable {w i j n m b f a : ℕ} {x y z : Config w} {P : OracleProgram} {c : Corpus}
def branch (i j b : ℕ) : OracleProgram := [.word (.sub 70 i j),.word (.bltz 70 b)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- SortOps
section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native
variable {w i j d t : ℕ} {x : Config w} {P : OracleProgram}
theorem divide (c : Corpus) (h : P[x.pc]?=some (.word (.udiv d i j)))
    (size : (x.mem i).toNat/(x.mem j).toNat=t) :
    ∃ y,Span P c x y 1 ∧ Writes x y d t x.input := by
  apply put (x.mem i / x.mem j) _ (s4b_not_completed_at _ _ _ h (by simp))
  · rw [BitVec.toNat_udiv,size]
  · rw [step_word _ _ _ _ h]
    simp [DynBrooks.step,List.getElem?_map,h,underlying,BitVec.udiv_eq]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- SortState
section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf
variable {w b F p q n s r exit i j : ℕ} {x y z : Config w} {P : OracleProgram} {c : Corpus}
theorem Cost.seq (g : Cost P c x y i) (f : Cost P c y z j) : Cost P c x z (i+j) := by
  obtain ⟨a,u,m⟩ := g.ev
  obtain ⟨b,v,n⟩ := f.ev
  exact ⟨⟨a+b,by omega,m.seq n⟩,f.inp.trans g.inp⟩
theorem Cost.weaken (g : Cost P c x y i) (h : i≤j) : Cost P c x y j := by
  obtain ⟨a,u,m⟩ := g.ev
  exact ⟨⟨a,by omega,m⟩,g.inp⟩
theorem Span.cost (g : Span P c x y i) (h : y.input=x.input) : Cost P c x y i := ⟨⟨i,le_rfl,g⟩,h⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- LogLoop
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w b n s : ℕ} {P : OracleProgram} {x : Config w}
open Native
variable {i j : ℕ}
theorem log_branch (c : Corpus) (code : At P x.pc (branch i j b))
    (hw : 1≤w) (a : (x.mem i).toNat<2^(w-1)) (d : (x.mem j).toNat<2^(w-1)) :
    ∃ y,Cost P c x y 2 ∧ (∀ r, r≠70 → y.mem r=x.mem r) ∧ y.pc=if (x.mem i).toNat < (x.mem j).toNat then b else x.pc+2 := by
  let u := x.assign 70 (x.mem i-x.mem j)
  have e : Span P c x u 1 := Span.one (s4b_step_sub _ _ _ _ _ _ code.hd)
    (s4b_not_completed_at _ _ _ code.hd (by simp)) rfl
  have pc : P[u.pc]?=some (.word (.bltz 70 b)) := code.tail.hd
  have keep (r : ℕ) (p : r≠70) : u.mem r=x.mem r :=
    assign_mem_ne _ _ _ _ p
  split_ifs with h
  · have sign : (u.mem 70).msb=true := by
      unfold u;rw [assign_mem_self];exact s4b_msb_sub_lt _ _ hw (by omega) (by omega)
    have last : Span P c u {u with pc:=b} 1 :=
      Span.one (s4b_step_bltz_taken _ _ _ _ _ pc sign) (s4b_not_completed_at _ _ _ pc (by simp)) rfl
    exact ⟨_,⟨⟨2,by decide,e.seq last⟩,rfl⟩,keep,rfl⟩
  · have sign : (u.mem 70).msb=false := by
      unfold u;rw [assign_mem_self];exact s4b_msb_sub_ge _ _ (by omega) (by omega)
    have last : Span P c u {u with pc:=u.pc+1} 1 :=
      Span.one (s4b_step_bltz_fall _ _ _ _ _ pc sign) (s4b_not_completed_at _ _ _ pc (by simp)) rfl
    exact ⟨_,⟨⟨2,by decide,e.seq last⟩,rfl⟩,keep,rfl⟩
def logLoop (b : ℕ) := branch 40 62 (b+5) ++
  [.word (.udiv 40 40 62),.word (.add 63 63 44),.word (.jmp b)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- SlotRegs
section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w s m p r : ℕ} {P : OracleProgram} {x : Config w}
def slotRestore : OracleProgram := [
  .word (.add 53 60 45),
  .word (.add 58 61 45)]
theorem slotRestore_run (c : Corpus) (code : At P x.pc slotRestore)
    (src : s<2^w) (root : m<2^w)
    (r45 : (x.mem 45).toNat=0)
    (r60 : (x.mem 60).toNat=s)
    (r61 : (x.mem 61).toNat=m)
    : ∃ y, Cost P c x y 2 ∧ y.pc=x.pc+2 ∧
      (y.mem 53).toNat=s ∧
      (y.mem 58).toNat=m ∧
      ∀ i, i≠53 → i≠58 → y.mem i=x.mem i := by
  have pc1 : P[x.pc]?=some (.word (.add 53 60 45)) := by
    exact code.hd
  obtain ⟨x1,e1,g1⟩ := add c (n:=s) pc1 (by rw [r60, r45] <;> omega) (by omega)
  have pc2 : P[x1.pc]?=some (.word (.add 58 61 45)) := by
    rw [g1.pc]
    exact code.tail.hd
  obtain ⟨x2,e2,g2⟩ := add c (n:=m) pc2 (by rw [g1.same 61 (by decide), r61, g1.same 45 (by decide), r45] <;> omega) (by omega)
  refine ⟨_, ((e1.cost g1.inp).seq (e2.cost g2.inp)), ?_, ?_, ?_, ?_⟩
  · rw [g2.pc, g1.pc]
  · rw [g2.same 53 (by decide), g1.val]
  · rw [g2.val]
  · intro i h53 h58
    rw [g2.same _ h58, g1.same _ h53]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Vector
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w b exit d p : ℕ} {P : OracleProgram} {x : Config w}
def vector (b exit : ℕ) : OracleProgram :=
  guard 55 44 exit ++ (emit 46 44 [53] ++ [.word (.add 53 53 58),.word (.jmp b)])
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Stage
section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf
variable {w N a k b exit : ℕ} {c : Corpus} {db : Dictionary} {edit : Bool}
variable {P : OracleProgram} {x : Config w}
theorem capacity (hN : 2≤N) (wide : 5*Nat.clog 2 (N+a+3) ≤ w) :
    128+64*N+a < base w := by
  have e : N+a+3 ≤ 2^Nat.clog 2 (N+a+3) := Nat.le_pow_clog (by decide) _
  have pow : (N+a+3)^5 ≤ 2^w := by
    apply (Nat.pow_le_pow_left e 5).trans
    rw [←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) wide
  have lower : 625 ≤ (N+a+3)^4 := Nat.pow_le_pow_left (show 5≤N+a+3 by omega) 4
  have le := Nat.mul_le_mul_right (N+a+3) lower
  rw [←pow_succ] at le
  have t := le.trans pow
  have := (quarters (fit hN wide).1).1
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- LiveCore
section
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config)
variable {w : ℕ}
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open PairedResources (F)
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {b i j r n u v : ℕ}
def At (P : OracleProgram) (b : ℕ) (code : OracleProgram) : Prop :=
  ∀ i (hi : i < code.length), P[b+i]? = some code[i]
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x0 : Config w} {b dst h n m a : ℕ}
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open Fast (labels intervalsFor query)
variable {w : ℕ}
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
end

-- LiveFast
section
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem units_add (w : ℕ → ℕ) (a b : List Entry) :
    units w (a++b) = units w a + units w b := by simp [units]
theorem units_perm (w : ℕ → ℕ) {a b : List Entry} (h : a.Perm b) :
    units w a = units w b := ((h.map _).map _).sum_eq
theorem space_add (w : ℕ → ℕ) (a b : Tables) :
    space w (a++b) = space w a + space w b := by simp [space]
theorem load_add (w : ℕ → ℕ) (bs : List Bucket) (a b : List Item) :
    load w bs (a++b) = load w bs a + load w bs b := by
  simp only [load,grouped,List.flatMap_append,units_add]
theorem load_total (w : ℕ → ℕ) (key : Entry → ℕ) (db : List Entry) :
    let bs := bins key db
    load w bs (weights bs) = units w db ∧ space w [terminal bs] = units w db := by
  intro bs
  let cmp := fun a b : Entry => decide (key a ≤ key b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => key a ≤ key b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) db
    simpa only [cmp,decide_eq_true_eq] using h
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good key bs := gather_spec key _ sort
  have hx := units_perm w (List.mergeSort_perm db cmp)
  constructor
  · unfold load
    rw [all_groups h.2.1, h.1]
    exact hx
  · simpa only [space,List.flatten_cons,List.flatten_nil,List.append_nil,terminal,h.1,units] using hx
theorem units_peel (w : ℕ → ℕ) (rows : List Entry) : units w (peel rows) ≤ units w rows := by
  induction rows with
  | nil => exact le_rfl
  | cons e es ih =>
    rcases e with ⟨i,_|⟨x,xs⟩⟩
    · rw [show peel ((i,[])::es) = peel es by simp [peel]]
      exact ih.trans (by simp [units])
    · rw [show peel ((i,x::xs)::es) = (i,xs)::peel es by simp [peel]]
      exact Nat.add_le_add_left ih (w i)
theorem units_expand (w : ℕ → ℕ) (edit : Bool) (r : Word) (xs : List Entry) :
    units w (expand edit r xs) ≤ 3 * units w xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have n : (dc edit r x.2).length ≤ 3 := by
      cases edit <;> simp only [dc,copies,HammingDispatch.corrected] <;>
        cases r.drop (lcp r x.2) <;> cases x.2.drop (lcp r x.2) <;> simp
    have e : expand edit r (x::xs) =
        ((dc edit r x.2).map fun t => (x.1,t)) ++ expand edit r xs := rfl
    have bound (ys : List Word) : units w (ys.map fun t => (x.1,t)) = ys.length * w x.1 := by
      induction ys with
      | nil => simp [units]
      | cons y ys h =>
        rw [List.map_cons,List.length_cons,Nat.succ_mul]
        change w x.1 + _ = _
        rw [← h,Nat.add_comm]; rfl
    rw [e,units_add,bound]
    change _ ≤ 3 * (w x.1 + units w xs)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ n) ih
theorem units_drop (w : ℕ → ℕ) (d : ℕ) (rows : List Entry) :
    units w (dropRows d rows) = units w rows := by simp [dropRows,units,Function.comp_def]
theorem depth_mono {m n : ℕ} (h : m ≤ n) : depth m ≤ depth n :=
  Nat.succ_le_succ (Nat.log_mono_right h)
theorem depth_expand {n d : ℕ} (hn : n < 2^d) {m : ℕ} (hm : m ≤ 3*n) : depth m ≤ d+2 := by
  by_cases hz : m = 0
  · simp [depth,hz]
  have hh : m < 2^(d+2) := by rw [Nat.pow_add]; omega
  exact Nat.log_lt_of_lt_pow hz hh
theorem space_le {a k : ℕ} {w : ℕ → ℕ} {prev : Catalog} (h : spaceBound a k w prev)
    (db : List Entry) (d u : ℕ) (hd : depth db.length ≤ d) (hu : units w db ≤ u) :
    space w (prev db) ≤ s3b_bud a d k * u :=
  (h db).trans (Nat.mul_le_mul (s3b_bud_mono a hd k) hu)
theorem inner_pack_bound {a k : ℕ} {w : ℕ → ℕ} {prev : Catalog}
    (h : spaceBound a k w prev) (rows : List Entry) :
    packBound a k w (bins tag rows) (innerPack prev rows) := by
  intro z d incl hd
  let ys := pieceRows (bins tag rows) z
  have size : ys.length = mass (members z) := group_mass _ _ incl
  have hu := depth_expand hd (show ys.length ≤ 3 * mass (members z) by omega)
  have hl := space_le h ys (d+2) _ hu le_rfl
  have hr := space_le h (peel ys) (d+2) _ ((depth_mono (peel_le ys)).trans hu) (units_peel w ys)
  change space w (prev ys ++ prev (peel ys)) ≤ 4 * _ * units w ys
  rw [space_add,Nat.mul_assoc]
  omega
theorem outer_pack_bound {a k : ℕ} {w : ℕ → ℕ} {prev : Catalog}
    (h : spaceBound a k w prev) (edit : Bool) (db : List Entry) :
    packBound a k w (groups db) (sidePack edit prev db) := by
  intro z d incl hd
  let ys := pieceRows (groups db) z
  have size : ys.length = mass (members z) :=
    grouped_mass (groups db) (infos (off db) db).2.1.1 _ incl
  have hu := depth_expand hd (show ys.length ≤ 3 * mass (members z) by omega)
  have he := depth_expand hd ((expand_size edit (ref db) ys).trans (Nat.mul_le_mul_left 3 size.le))
  have hr := space_le h ys (d+2) _ hu le_rfl
  have hl := space_le h _ (d+2) _ he (units_expand w edit (ref db) ys)
  change space w (prev (expand edit (ref db) ys) ++ prev ys) ≤ 4 * _ * units w ys
  rw [space_add,Nat.mul_assoc]
  rw [Nat.mul_left_comm] at hl
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem median_split (xs : List Item) (q : ℕ) (h : q < mass xs) :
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
theorem weight_mass {i : Item} {xs : List Item} (h : i ∈ xs) : i.2 ≤ mass xs := by
  induction xs with
  | nil => contradiction
  | cons j ys ih =>
    rw [show mass (j::ys) = j.2 + mass ys by simp [mass]]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h
      omega
theorem empty_cost {a k : ℕ} {w : ℕ → ℕ} {bs : List Bucket} {pack : Piece → Tables}
    (h : packBound a k w bs pack) (leaf : Item → Tables) :
    space w (inventory pack leaf .empty) = 0 := by
  have h0 := h (.sub .empty) 0 (by simp [members,contents]) (by simp [members,contents,mass])
  simpa [members,contents,load,grouped,units,inventory] using h0
theorem join_cost (b u c l x r p g t al ar : ℕ)
    (h : u + 12*b ≤ c) (hl : al ≤ (u + 8*b)*l) (hr : ar ≤ (u + 8*b)*r)
    (hp : p + 8*b*x ≤ c*x) (hg : g ≤ 4*b*(l+x+r)) (ht : t ≤ 4*b*x) :
    g + t + p + al + ar ≤ c * (l+x+r) := by
  have gl := Nat.mul_le_mul_right l h
  have gr := Nat.mul_le_mul_right r h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at gl gr hl hr hp hg ht ⊢
  omega
theorem tree_step {a k : ℕ} {w : ℕ → ℕ} {bs : List Bucket}
    {pack : Piece → Tables} (h : packBound a k w bs pack) (leaf : Item → Tables)
    (pos : ∀ i ∈ weights bs, 0 < i.2)
    (f c : ℕ) (xs : List Item) (incl : ∀ i ∈ xs, i ∈ weights bs) (hd : mass xs < 2^(f+1))
    (hc : s3b_bud a f (k+1) + 12 * s3b_bud a (f+3) k ≤ c)
    (hp : ∀ i ∈ xs, space w (leaf i) + 8 * s3b_bud a (f+3) k * load w bs [i] ≤ c * load w bs [i])
    (ih : ∀ ys : List Item, (∀ i ∈ ys, i ∈ weights bs) → mass ys < 2^f →
      space w (inventory pack leaf (build f ys)) ≤ overflow a f k * load w bs ys) :
    space w (inventory pack leaf (build (f+1) xs)) ≤ c * load w bs xs := by
  by_cases he : xs = []
  · subst xs
    simp [build,WeightedGroups.split,empty_cost h leaf]
  have hm : 0 < mass xs := by
    cases xs with
    | nil => contradiction
    | cons i xs =>
      have := pos i (incl i (by simp))
      simp [mass]
      omega
  obtain ⟨l,i,r,ep,er,hl,hr⟩ := median_split xs (mass xs / 2) (by omega)
  rw [Nat.pow_succ] at hd
  have il : ∀ j ∈ l, j ∈ weights bs := fun j hj => incl j (by rw [er];simp [hj])
  have ir : ∀ j ∈ r, j ∈ weights bs := fun j hj => incl j (by rw [er];simp [hj])
  have ii : i ∈ xs := by rw [er];simp
  have dl : mass l < 2^f := by omega
  have dr : mass r < 2^f := by omega
  have el := (build_exact f l (fun j hj => pos _ (il j hj)) dl 0).1
  have ee := (build_exact f r (fun j hj => pos _ (ir j hj)) dr 0).1
  let z := Piece.sub (.node (build f l) i (build f r))
  have ez : members z = xs := by simp only [z,members,contents,el,ee];exact er.symm
  have hg := h z (f+1) (ez.symm ▸ incl) (by rw [ez,Nat.pow_succ]; exact hd)
  have ht := h (.one i) (f+1) (by simpa [members] using incl i ii)
    (by have := weight_mass ii; simp [members,mass,Nat.pow_succ]; omega)
  rw [ez,er,load_add,load_add] at hg
  have ho : overflow a f k ≤ s3b_bud a f (k+1) + 8*s3b_bud a (f+3) k :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (s3b_bud_mono a (by omega) k)) _
  simp only [build,ep,inventory,space_add]
  rw [show load w bs xs = load w bs l + load w bs [i] + load w bs r by rw [er,load_add,load_add]]
  exact join_cost _ _ _ _ _ _ _ _ _ _ _ hc
    ((ih l il dl).trans (Nat.mul_le_mul_right _ ho))
    ((ih r ir dr).trans (Nat.mul_le_mul_right _ ho)) (hp i ii) hg ht
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem subtree_cost {a k : ℕ} {w : ℕ → ℕ} {bs : List Bucket}
    {pack : Piece → Tables} {leaf : Item → Tables}
    (ha : 21 ≤ a) (h : packBound a k w bs pack) (hl : leafBound a k w bs leaf)
    (pos : ∀ i ∈ weights bs, 0 < i.2)
    (f : ℕ) (xs : List Item) (incl : ∀ i ∈ xs, i ∈ weights bs) (hd : mass xs < 2^f) :
    space w (inventory pack leaf (build f xs)) ≤ overflow a f k * load w bs xs := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [build,empty_cost h leaf]
    | cons i ys =>
      have := pos i (incl i (by simp))
      simp [mass] at hd
      omega
  | succ f ih =>
    apply tree_step h leaf pos f _ xs incl hd _ _ ih
    · have := Nat.mul_le_mul_right (s3b_bud a (f+3) k) ha
      rw [overflow,s3b_bud_step]
      change _ ≤ _ + 8 * s3b_bud a (f+3) k
      omega
    · intro i hi
      have hm := (weight_mass hi).trans_lt hd
      have hdi : depth i.2 ≤ f + 1 := Nat.log_lt_of_lt_pow (pos i (incl i hi)).ne' hm
      rw [overflow,Nat.add_mul]
      exact Nat.add_le_add_right ((hl i (incl i hi)).trans
        (Nat.mul_le_mul_right _ (s3b_bud_mono a hdi (k+1)))) _
theorem root_cost {a k : ℕ} {w : ℕ → ℕ} {bs : List Bucket}
    {pack : Piece → Tables} {leaf : Item → Tables}
    (ha : 21 ≤ a) (h : packBound a k w bs pack) (hl : leafBound a k w bs leaf)
    (pos : ∀ i ∈ weights bs, 0 < i.2)
    (R : ℕ) (hR : R ≤ 9)
    (hp : ∀ i ∈ weights bs,
      let d := depth (mass (weights bs))
      space w (leaf i) + (8+R)*s3b_bud a (d+2) k * load w bs [i] ≤
        s3b_bud a d (k+1) * load w bs [i]) :
    let d := depth (mass (weights bs))
    space w (inventory pack leaf (routeTree bs)) + R * s3b_bud a (d+2) k * load w bs (weights bs)
      ≤ s3b_bud a d (k+1) * load w bs (weights bs) := by
  let f := Nat.log 2 (mass (weights bs))
  let u := s3b_bud a (f+1) (k+1)
  let b := s3b_bud a (f+3) k
  have ub : s3b_bud a f (k+1) + 12*b + R*b ≤ u := by
    have m : (12+R)*b ≤ a*b := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at m
    unfold u
    rw [s3b_bud_step]
    unfold b at *
    omega
  have step : ∀ i ∈ weights bs, space w (leaf i) + 8*b*load w bs [i] ≤ (u - R*b)*load w bs [i] := by
    intro i hi
    have got : space w (leaf i) + (8+R)*b*load w bs [i] ≤ u*load w bs [i] := hp i hi
    rw [Nat.add_mul,Nat.add_mul,← Nat.add_assoc] at got
    rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le got
  have res := tree_step h leaf pos f (u-R*b) (weights bs) (fun i hh => hh)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (Nat.le_sub_of_add_le ub) step
    (subtree_cost ha h hl pos f)
  intro d
  exact (Nat.add_le_add_right res (R*b*load w bs (weights bs))).trans
    (by rw [← Nat.add_mul,Nat.sub_add_cancel (show R*b ≤ u by omega)]; exact le_rfl)
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem item_size {key : Entry → ℕ} {db : List Entry} {i : Item}
    (hi : i ∈ weights (bins key db)) :
    (contentsOf (bins key db) i.1).length = i.2 := by
  have h := grouped_mass _ (infos key db).2.1.1 [i] (by simpa using hi)
  simpa [grouped,mass] using h
theorem item_load (w : ℕ → ℕ) (bs : List Bucket) (i : Item) :
    load w bs [i] = units w (contentsOf bs i.1) := by simp [load,grouped]
theorem release_budget {a k R m y x d : ℕ} (ha : 21 ≤ a) (hR : R ≤ 9)
    (hd : d < depth m) (hy : y ≤ s3b_bud a d (k+1) * x) :
    y + (8+R) * s3b_bud a (depth m+2) k * x ≤ s3b_bud a (depth m) (k+1)*x := by
  let f := Nat.log 2 m
  have ht : d ≤ f := Nat.le_of_lt_succ hd
  have hp := hy.trans (Nat.mul_le_mul_right x (s3b_bud_mono a ht (k+1)))
  have hs := Nat.mul_le_mul_right x (Nat.mul_le_mul_right (s3b_bud a (f+3) k)
    (show 8 + R ≤ a by omega))
  rw [depth,s3b_bud_step,Nat.add_mul (a*_ ),Nat.add_comm (a*_*x)]
  exact Nat.add_le_add hp hs
theorem halved_pivot {a k R : ℕ} {w : ℕ → ℕ} {bs : List Bucket} {leaf : Item → Tables}
    {i : Item} (ha : 21 ≤ a) (hR : R ≤ 9) (hi : 0 < i.2)
    (hh : 2*i.2 ≤ mass (weights bs))
    (hl : space w (leaf i) ≤ s3b_bud a (depth i.2) (k+1) * load w bs [i]) :
    pivotOK a k R w bs leaf i := by
  refine ⟨hl,release_budget ha hR ?_ hl⟩
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (mass (weights bs))
  rw [Nat.pow_succ] at h
  exact Nat.lt_succ_of_le (Nat.log_lt_of_lt_pow hi.ne' (by omega))
theorem empty_pivot {a k R : ℕ} {w : ℕ → ℕ} {bs : List Bucket} {leaf : Item → Tables}
    {i : Item} (ha : 21 ≤ a) (hR : R ≤ 9) (he : leaf i = []) :
    pivotOK a k R w bs leaf i := by
  have h : space w (leaf i) = 0 := by simp [he,space]
  refine ⟨by rw [h]; exact Nat.zero_le _, release_budget (d := 0) ha hR (Nat.succ_pos _) ?_⟩
  rw [h];exact Nat.zero_le _
theorem charge_tree {a k R : ℕ} {w : ℕ → ℕ} {key : Entry → ℕ} {db : List Entry}
    {pack : Piece → Tables} {leaf : Item → Tables}
    (ha : 21 ≤ a) (hR : R ≤ 9) (h : packBound a k w (bins key db) pack)
    (hl : ∀ i ∈ weights (bins key db), pivotOK a k R w (bins key db) leaf i) :
    space w (inventory pack leaf (routeTree (bins key db))) +
      R*s3b_bud a (depth db.length+2) k * units w db ≤
      s3b_bud a (depth db.length) (k+1) * units w db := by
  have hr := root_cost ha h (leaf := leaf) (fun i hi => (hl i hi).1)
    (infos key db).2.2 R hR (fun i hi => (hl i hi).2)
  simpa only [(infos key db).1,(load_total w key db).1] using hr
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem positive_tag_half (db : List Entry) (i : Item)
    (hi : i ∈ weights (bins tag (terminalRows db))) (hne : i.1 ≠ 0) :
    2*i.2 ≤ mass (weights (bins tag (terminalRows db))) := by
  let rows := terminalRows db
  obtain ⟨x,hx⟩ : ∃ x, i.1 = x+1 := ⟨i.1-1,by omega⟩
  have hp := (bucket_partition_local tag rows i.1).2.1
  rw [(exact_bin tag rows i.1).2] at hp
  rw [(infos tag (terminalRows db)).1,← item_size hi,hp.length_eq,hx]
  exact terminal_balance db x
theorem inner_size {a k : ℕ} {w : ℕ → ℕ} {prev next : Catalog} (db : List Entry)
    (ha : 21 ≤ a) (h : spaceBound a k w prev) (ht : spaceBound a (k+1) w next) :
    let rows := terminalRows db
    space w (innerTable prev next rows) + 9*s3b_bud a (depth rows.length+2) k * units w rows ≤
      s3b_bud a (depth rows.length) (k+1) * units w rows := by
  intro rows
  apply charge_tree ha (by decide : 9 ≤ 9) (inner_pack_bound h rows)
    (leaf := innerLeaf next rows)
  intro i hi
  by_cases he : i.1 = 0
  · exact empty_pivot ha (by decide) (by simp [innerLeaf,he])
  refine halved_pivot ha (by decide) ((infos tag rows).2.2 i hi) (positive_tag_half db i hi he) ?_
  rw [innerLeaf,if_neg he,item_load]
  exact space_le ht _ _ _ (depth_mono ((peel_le _).trans (item_size hi).le)) (units_peel w _)
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem pivot_offset (db : List Entry) {i : Item} (hi : i ∈ weights (groups db)) :
    i.1 ≤ (ref db).length := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hn,hs⟩ := (infos (off db) db).2.1.2 b hb
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
  change b.1 ≤ _
  rw [← hs e he]
  exact cut_left db e.2
theorem terminal_pivot {a k : ℕ} {w : ℕ → ℕ} {prev next : Catalog} (db : List Entry)
    (ha : 21 ≤ a) (h : spaceBound a k w prev) (ht : spaceBound a (k+1) w next)
    (i : Item) (hi : i ∈ weights (groups db)) (he : i.1 = (ref db).length) :
    pivotOK a k 1 w (groups db) (branchLeaf prev next db) i := by
  have er : terminalRows db = dropRows i.1 (contentsOf (groups db) i.1) := by rw [he];rfl
  have hs : (terminalRows db).length = i.2 := by
    rw [er,dropRows,List.length_map]
    exact item_size hi
  have hw : units w (terminalRows db) = load w (groups db) [i] := by rw [er,units_drop,item_load]
  have hleaf : branchLeaf prev next db i = innerTable prev next (terminalRows db) := by
    simp only [branchLeaf,if_pos he,er]
  have h0 := inner_size db ha h ht
  dsimp only at h0
  rw [hs,hw,← hleaf] at h0
  have base := (Nat.le_add_right _ _).trans h0
  refine ⟨base,?_⟩
  rcases (depth_mono (weight_mass hi)).eq_or_lt with heq|hlt
  · rw [← heq]
    exact h0
  · exact release_budget ha (by decide) hlt base
theorem branch_pivot {a k : ℕ} {w : ℕ → ℕ} {prev next : Catalog} (db : List Entry)
    (ha : 21 ≤ a) (h : spaceBound a k w prev) (ht : spaceBound a (k+1) w next)
    (i : Item) (hi : i ∈ weights (groups db)) :
    pivotOK a k 1 w (groups db) (branchLeaf prev next db) i := by
  by_cases he : i.1 = (ref db).length
  · exact terminal_pivot db ha h ht i hi he
  have hh := s3b_bin_half db i hi (lt_of_le_of_ne (pivot_offset db hi) he)
  refine halved_pivot ha (by decide) ((infos (off db) db).2.2 i hi) hh ?_
  simp only [branchLeaf,if_neg he,item_load]
  apply space_le ht
  · rw [dropRows,List.length_map]
    exact depth_mono (item_size hi).le
  · rw [units_drop]
theorem step_size {a k : ℕ} {w : ℕ → ℕ} {prev next : Catalog}
    (ha : 21 ≤ a) (h : spaceBound a k w prev) (ht : spaceBound a (k+1) w next) (edit : Bool) :
    spaceBound a (k+1) w (catalogStep edit prev next) := by
  intro db
  have hc := charge_tree ha (by decide : 1 ≤ 9) (outer_pack_bound h edit db) (branch_pivot db ha h ht)
  change space w ([terminal (groups db)] ++ treeTable edit prev next db) ≤ _
  rw [space_add,Nat.add_comm]
  have hu : space w [terminal (groups db)] = units w db := (load_total w (off db) db).2
  rw [hu]
  refine le_trans (Nat.add_le_add_left ?_ _) hc
  rw [Nat.one_mul]
  exact Nat.le_mul_of_pos_left _ (s3b_bud_pos (by omega) _ _)
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem walk_size {a k : ℕ} {w : ℕ → ℕ} {prev : Catalog}
    (ha : 21 ≤ a) (h : spaceBound a k w prev) (edit : Bool) (f : ℕ) :
    spaceBound a (k+1) w (tableWalk edit prev f) := by
  induction f with
  | zero => intro db; simp [tableWalk,space]
  | succ f ih =>
    intro db
    rw [tableWalk]
    split
    · simp [space]
    · exact step_size ha h ih edit db
theorem tables_size (a k : ℕ) (ha : 21 ≤ a) (edit : Bool) (w : ℕ → ℕ) :
    spaceBound a k w (tables edit k) := by
  induction k with
  | zero =>
    intro db
    rw [tables]
    split
    · simp [space]
    · rw [s3b_bud_zero,Nat.one_mul]
      simpa [space,units,zeroLabD] using (units_perm w (sortRows_perm db)).le
  | succ k ih =>
    intro db
    rw [tables]
    exact walk_size ha ih edit _ db
theorem sum_ones (xs : List ℕ) : (xs.map fun _ => (1 : ℕ)).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_comm]
theorem length_bound (edit : Bool) (k : ℕ) (db : List Entry) :
    (labels edit k db).length ≤ s3b_bud 21 (depth db.length) k * db.length := by
  have h := tables_size 21 k le_rfl edit (fun _ => 1) db
  rw [space,units,sum_ones,sum_ones,List.length_map] at h
  exact h
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
end
end

-- LiveLink
section
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open PairedResources (F)
open Fast (labels intervalsFor query)
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open Fast (labels intervalsFor query)
variable {w : ℕ}
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open DynBrooks (Config)
open Native
variable {w : ℕ}
namespace Assembly
open Fast (query intervalsFor)

end Assembly
end DynApproxIdx.Main.StaticErrataOracleIndex
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open ErrataCosts Fast
open StaticErrataOracleIndex.Build (base)
theorem envelope {k e d : ℕ} (hd : d ≤ e) (hk : k ≤ e) :
    s3b_bud 21 d k ≤ 2^(9*e) := by
  have ha := Nat.pow_le_pow_left (show 21 ≤ (2:ℕ)^5 by decide) k
  have hb := Nat.choose_le_two_pow (d+3*k) k
  apply (Nat.mul_le_mul ha hb).trans
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace Assembly
open DynBrooks (Config)
open Native
open Fast (labels)
open DynApproxIdx.Main.StaticErrataOracleIndex.Build (Span)
end Assembly
end DynApproxIdx.Main.StaticErrataOracleIndex
end
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open StaticErrataOracleIndex.Build (Staged Span raw)
open Leaf (Tape regs)
open Fast (labels tables)
variable {w : ℕ}
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open StaticErrataOracleIndex.Build (base Span Staged)
open Fast (labels)
variable {w : ℕ}
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
end

-- Pointers
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w b exit d p : ℕ} {P : OracleProgram} {x : Config w}
structure PointerOut (x y : Config w) (d p n exit stride : ℕ) : Prop where
  pc : y.pc=exit
  inp : y.input=x.input
  dest : (y.mem 46).toNat=d+n
  data : ∀ i,i<n → (y.mem (d+i)).toNat=p+stride*i
  keep : ∀ j,j≠46 → j≠53 → j≠55 → (j<d ∨ d+n≤j) → y.mem j=x.mem j
theorem pointer_run (c : Corpus) (n stride : ℕ) (code : At P b (vector b exit))
    (hw : 1≤w) (max : 1<2^(w-1)) (small : n<2^(w-1)) (low : 128≤d)
    (hi : d+n<2^w) (fit : p+stride*n<2^w)
    (pc : x.pc=b) (count : (x.mem 55).toNat=n) (one : (x.mem 44).toNat=1)
    (dest : (x.mem 46).toNat=d) (src : (x.mem 53).toNat=p) (six : (x.mem 58).toNat=stride) :
    ∃ y, Span P c x y (6*n+2) ∧ PointerOut x y d p n exit stride := by
  induction n generalizing x d p with
  | zero =>
    have head : At P x.pc (guard 55 44 exit) := by rw [pc];exact code.left
    obtain ⟨y,e,py,iy,fy⟩ := stop c head hw count one max
    exact ⟨y,e,py,iy,by rw [fy _ (by decide),dest,Nat.add_zero],by simp,fun j _ _ ne _ => fy j ne⟩
  | succ n ih =>
    rw [Nat.mul_succ] at fit
    have head : At P x.pc (guard 55 44 exit) := by rw [pc];exact code.left
    obtain ⟨u,e1,pc1,in1,left,f1⟩ := more c head count one small
    have body : At P u.pc (emit 46 44 [53] ++ [.word (.add 53 53 58),.word (.jmp b)]) := by
      rw [pc1,pc];exact code.right
    obtain ⟨v,e2,g⟩ := emit_run c body.left low (by simp;omega) (by decide) (by decide)
      (by decide) (by simp) (by rw [f1 _ (by decide),dest]) (by rw [f1 _ (by decide),one])
    have step : P[v.pc]?=some (.word (.add 53 53 58)) := by rw [g.pc];exact body.right.hd
    have fix (r : ℕ) (a : r≠46) (b : r≠55) (s : r<d ∨ d+1≤r) : v.mem r=x.mem r :=
      (g.keep r a s).trans (f1 r b)
    obtain ⟨t,e3,h⟩ := add c (n:=p+stride) step (by
      rw [fix _ (by decide) (by decide) (by omega),fix _ (by decide) (by decide) (by omega),src,six])
      (by omega)
    have last : P[t.pc]?=some (.word (.jmp b)) := by rw [h.pc,g.pc];exact body.right.tail.hd
    let q := {t with pc:=b}
    have e4 : Span P c t q 1 := jump c last
    have keep (r : ℕ) (a : r≠46) (b : r≠53) (z : r≠55) (s : r<d ∨ d+1≤r) :
        q.mem r=x.mem r := (h.same r b).trans (fix _ a z s)
    have ready : (q.mem 55).toNat=n := by
      change (t.mem 55).toNat=_
      rw [h.same _ (by decide),g.keep _ (by decide) (.inl (by omega)),left]
    have ptr : (q.mem 46).toNat=d+1 := by
      change (t.mem 46).toNat=_
      rw [h.same _ (by decide),g.endPtr];rfl
    obtain ⟨y,e5,r⟩ := ih (x:=q) (p:=p+stride) (d:=d+1) (by omega) (by omega) (by omega)
      (by omega) rfl ready (by rw [keep _ (by decide) (by decide) (by decide) (by omega),one])
      ptr h.val (by rw [keep _ (by decide) (by decide) (by decide) (by omega),six])
    rw [show 6*n.succ+2=2+2+1+1+(6*n+2) by omega]
    refine ⟨y,(((e1.seq e2).seq e3).seq e4).seq e5,r.pc,r.inp.trans (h.inp.trans (g.inp.trans in1)),
      by rw [r.dest];omega,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        have val : (v.mem d).toNat=(u.mem 53).toNat := g.data 0 (by simp)
        rw [Nat.add_zero,r.keep _ (by omega) (by omega) (by omega) (.inl (by omega))]
        change (t.mem d).toNat=_
        rw [h.same _ (by omega),val,f1 _ (by decide),src];simp
      | succ i =>
        rw [show d+i.succ=d+1+i by omega,r.data i (by omega),Nat.mul_succ];omega
    · intro j a b z sep
      exact (r.keep j a b z (by omega)).trans (keep j a b z (by omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- SlotBounds
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
theorem slot_capacity {N a K w base : ℕ}
    (hk : K ≤ 4*(Nat.log 2 N+1)) (hw : 20 * Nat.clog 2 (N+a+3) ≤ w)
    (hb : base ≤ 3 * 2^(w-3)) :
    slotEnd K base (base+32*(Nat.log 2 N+1)) < 2^(w-1) := by
  let e := Nat.clog 2 (N+a+3)
  have hscale : N+a+3 ≤ 2^e := Nat.le_pow_clog (by decide) _
  have he : 1 ≤ e := by
    by_contra h
    rw [show e = 0 by omega] at hscale
    simp at hscale
  change 20*e ≤ w at hw
  have hl := Nat.log_le_self 2 N
  let n := 32*(Nat.log 2 N+1)
  have hsize : slotSize K ≤ 32*2^e := by unfold slotSize; omega
  have hcount : n+1 ≤ 33*2^e := by unfold n;omega
  have hh := Nat.mul_le_mul hsize hcount
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at hh
  have le := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e ≤ e+e by omega)
  have large := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e+e+11 ≤ w-3 by omega)
  rw [Nat.pow_add _ (e+e) 11] at large
  have half : (2:ℕ)^(w-1) = 2^(w-3)*4 := by
    rw [show w-1=w-3+2 by omega,Nat.pow_add]
  change slotEnd K base (base+n) < _
  unfold slotEnd slotCount
  rw [Nat.add_sub_cancel_left]
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- LabelSetup
section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w q m n : ℕ} {P : OracleProgram} {x : Config w}
def labelSetup : OracleProgram := [
  .word (.add 60 53 55),
  .word (.add 61 58 45),
  .word (.add 46 60 44),
  .word (.add 59 46 55),
  .word (.add 53 53 44),
  .word (.add 58 44 45)]
theorem labelSetup_run (c : Corpus) (code : At P x.pc labelSetup)
    (room : q+1+2*n<2^w) (low : 128 ≤ q) (root : m<2^w)
    (r44 : (x.mem 44).toNat=1)
    (r45 : (x.mem 45).toNat=0)
    (r53 : (x.mem 53).toNat=q)
    (r55 : (x.mem 55).toNat=n)
    (r58 : (x.mem 58).toNat=m)
    : ∃ y, Cost P c x y 6 ∧ y.pc=x.pc+6 ∧
      (y.mem 60).toNat=q+n ∧
      (y.mem 61).toNat=m ∧
      (y.mem 46).toNat=q+n+1 ∧
      (y.mem 59).toNat=q+n+1+n ∧
      (y.mem 53).toNat=q+1 ∧
      (y.mem 58).toNat=1 ∧
      ∀ i, i≠60 → i≠61 → i≠46 → i≠59 → i≠53 → i≠58 → y.mem i=x.mem i := by
  have pc1 : P[x.pc]?=some (.word (.add 60 53 55)) := by
    exact code.hd
  obtain ⟨x1,e1,g1⟩ := add c (n:=q+n) pc1 (by rw [r53, r55] <;> omega) (by omega)
  have pc2 : P[x1.pc]?=some (.word (.add 61 58 45)) := by
    rw [g1.pc]
    exact code.tail.hd
  obtain ⟨x2,e2,g2⟩ := add c (n:=m) pc2 (by rw [g1.same 58 (by decide), r58, g1.same 45 (by decide), r45] <;> omega) (by omega)
  have pc3 : P[x2.pc]?=some (.word (.add 46 60 44)) := by
    rw [g2.pc, g1.pc]
    exact code.tail.tail.hd
  obtain ⟨x3,e3,g3⟩ := add c (n:=q+n+1) pc3 (by rw [g2.same 60 (by decide), g1.val, g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc4 : P[x3.pc]?=some (.word (.add 59 46 55)) := by
    rw [g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.hd
  obtain ⟨x4,e4,g4⟩ := add c (n:=q+n+1+n) pc4 (by rw [g3.val, g3.same 55 (by decide), g2.same 55 (by decide), g1.same 55 (by decide), r55] <;> omega) (by omega)
  have pc5 : P[x4.pc]?=some (.word (.add 53 53 44)) := by
    rw [g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.hd
  obtain ⟨x5,e5,g5⟩ := add c (n:=q+1) pc5 (by rw [g4.same 53 (by decide), g3.same 53 (by decide), g2.same 53 (by decide), g1.same 53 (by decide), r53, g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc6 : P[x5.pc]?=some (.word (.add 58 44 45)) := by
    rw [g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.hd
  obtain ⟨x6,e6,g6⟩ := add c (n:=1) pc6 (by rw [g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44, g5.same 45 (by decide), g4.same 45 (by decide), g3.same 45 (by decide), g2.same 45 (by decide), g1.same 45 (by decide), r45] <;> omega) (by omega)
  refine ⟨_, ((((((e1.cost g1.inp).seq (e2.cost g2.inp)).seq (e3.cost g3.inp)).seq (e4.cost g4.inp)).seq (e5.cost g5.inp)).seq (e6.cost g6.inp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
  · rw [g6.same 60 (by decide), g5.same 60 (by decide), g4.same 60 (by decide), g3.same 60 (by decide), g2.same 60 (by decide), g1.val]
  · rw [g6.same 61 (by decide), g5.same 61 (by decide), g4.same 61 (by decide), g3.same 61 (by decide), g2.val]
  · rw [g6.same 46 (by decide), g5.same 46 (by decide), g4.same 46 (by decide), g3.val]
  · rw [g6.same 59 (by decide), g5.same 59 (by decide), g4.val]
  · rw [g6.same 53 (by decide), g5.val]
  · rw [g6.val]
  · intro i h60 h61 h46 h59 h53 h58
    rw [g6.same _ h58, g5.same _ h53, g4.same _ h59, g3.same _ h46, g2.same _ h61, g1.same _ h60]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- LabelCode
section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w q m n : ℕ} {P : OracleProgram} {x : Config w}
def labelCode (b : ℕ) : OracleProgram :=
  labelSetup ++ (.word (.store 60 55) :: (vector (b+7) (b+13) ++ slotRestore))
theorem label_length (b : ℕ) : (labelCode b).length = 15 := rfl
theorem label_run (C : Corpus) (code : At P x.pc (labelCode x.pc))
    (hw : 1 ≤ w) (low : 128 ≤ q) (room : q+1+2*n < 2^(w-1))
    (one : (x.mem 44).toNat=1) (zero : (x.mem 45).toNat=0)
    (src : (x.mem 53).toNat=q) (root : (x.mem 58).toNat=m) (count : (x.mem 55).toNat=n) :
    ∃ y, Cost P C x y (6*n+11) ∧ y.pc=x.pc+15 ∧
      (y.mem 53).toNat=q+n ∧ (y.mem 58).toNat=m ∧ (y.mem 59).toNat=q+n+1+n ∧
      (y.mem (q+n)).toNat=n ∧
      (∀ i, i<n → (y.mem (q+n+1+i)).toNat=q+i+1) ∧
      (∀ i, (i=40 ∨ i=44 ∨ i=45 ∨ (128≤ i ∧ (i<q+n ∨ q+n+1+n≤ i))) → y.mem i=x.mem i) := by
  have half := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show w-1≤w by omega)
  obtain ⟨u,path,pc,bakA,bakB,dst,endPtr,start,inc,stable⟩ := labelSetup_run C code.left
    (by omega : q+1+2*n<2^w) low (by rw [←root];exact BitVec.isLt _) one zero src count root
  have st : P[u.pc]?=some (.word (.store 60 55)) := by rw [pc];exact code.right.hd
  obtain ⟨v,wrote,rv⟩ := store C st bakA (show (u.mem 55).toNat=n by
    rw [stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),count])
  have vectorAt : At P (x.pc+7) (vector (x.pc+7) (x.pc+13)) := code.right.tail.left
  have same (i : ℕ) (small : i<128) (cond : i=44 ∨ i=55) : v.mem i=x.mem i :=
    (rv.same i (by omega)).trans (stable _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))
  obtain ⟨z,loop,result⟩ := pointer_run C n 1 vectorAt hw (by omega) (by omega)
    (by omega : 128 ≤ q+n+1) (by omega) (by omega : q+1+1*n < 2^w)
    (by rw [rv.pc,pc]) (by rw [same _ (by omega) (by omega),count])
    (by rw [same _ (by omega) (by omega),one]) (by rw [rv.same _ (by omega),dst])
    (by rw [rv.same _ (by omega),start]) (by rw [rv.same _ (by omega),inc])
  have keep (i : ℕ) (lo : i<46 ∨ i=59 ∨ i=60 ∨ i=61 ∨ 128 ≤ i)
      (range : i<q+n ∨ q+n+1+n≤ i) : z.mem i=u.mem i :=
    (result.keep i (by omega) (by omega) (by omega) (by omega)).trans (rv.same _ (by omega))
  have last : At P z.pc slotRestore := by rw [result.pc];exact code.right.tail.right
  obtain ⟨y,back,stop,label,rootTag,restored⟩ :=
    slotRestore_run C (s:=q+n) (m:=m) last (by omega)
      (by rw [←root];exact BitVec.isLt _)
      (by rw [keep _ (by omega) (by omega),stable _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega),zero])
      (by rw [keep _ (by omega) (by omega),bakA])
      (by rw [keep _ (by omega) (by omega),bakB])
  have all := ((path.seq (wrote.cost rv.inp)).seq (loop.cost result.inp)).seq back
  refine ⟨y,all.weaken (by omega),by rw [stop,result.pc],label,rootTag,?_,?_,?_,?_⟩
  · rw [restored _ (by omega) (by omega),keep _ (by omega) (by omega),endPtr]
  · rw [restored _ (by omega) (by omega),result.keep _ (by omega) (by omega) (by omega)
      (by omega),rv.val]
  · intro i hi
    rw [restored _ (by omega) (by omega),result.data i hi]
    omega
  · intro i cond
    rw [restored _ (by omega) (by omega),keep _ (by omega) (by omega),
      stable _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- DispatchGraph
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
open MajorityReference EqualDepth
def keyLabels : Key → List ℕ
  | (0,xs) => zeroLabD xs
  | (_+1,xs) => terminal (groups xs)
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
open MajorityReference EqualDepth
def project (f : Indexer) : Catalog := fun db => (f db).map keyLabels
theorem enumerateTree_map (pack : Piece → Nodes) (leaf : Item → Nodes) (t : Tree) :
    (enumerateTree pack leaf t).map keyLabels =
      inventory (fun z => (pack z).map keyLabels) (fun i => (leaf i).map keyLabels) t := by
  induction t with
  | empty => rfl
  | node a x c ia ic => simp only [enumerateTree,inventory,List.map_append,ia,ic]
theorem iplan_map (prev next : Indexer) (rows : List Entry) :
    (iplan prev next rows).map keyLabels = innerTable (project prev) (project next) rows := by
  rw [iplan,innerTable,enumerateTree_map]
  congr 1
  · funext z;simp [ipack,innerPack,project]
  · funext i;simp [ileaf,innerLeaf,project];split <;> rfl
theorem oplan_map (edit : Bool) (prev next : Indexer) (db : List Entry) :
    (oplan edit prev next db).map keyLabels = treeTable edit (project prev) (project next) db := by
  rw [oplan,treeTable,enumerateTree_map]
  congr 1
  · funext z;simp [opack,sidePack,project]
  · funext i;simp only [oleaf,branchLeaf]
    split
    · exact iplan_map _ _ _
    · rfl
theorem walkNodes_map (edit : Bool) (k : ℕ) (prev : Indexer) (fuel : ℕ) :
    project (walkNodes edit k prev fuel) = tableWalk edit (project prev) fuel := by
  induction fuel with
  | zero => funext db;rfl
  | succ f ih =>
    funext db
    unfold project
    rw [walkNodes,tableWalk]
    split
    · rfl
    · rw [List.map_cons,oplan_map,ih]
      rfl
theorem graph_map (edit : Bool) (k : ℕ) : project (graph edit k) = tables edit k := by
  induction k with
  | zero =>
    funext db;unfold project;rw [graph,tables];split <;> rfl
  | succ k ih =>
    funext db
    rw [project,graph,tables]
    change project (walkNodes edit k (graph edit k) (depth db.length)) db = _
    rw [walkNodes_map,ih]
theorem key_size (key : Key) : (keyLabels key).length = key.2.length := by
  rcases key with ⟨_|k,db⟩
  · exact (List.length_map _).trans (sortRows_perm db).length_eq
  · exact terminal_length _ _
theorem graph_mass (edit : Bool) (k : ℕ) (db : List Entry) :
    ((graph edit k db).map (fun key => key.2.length)).sum =
      (labels edit k db).length := by
  rw [labels,← graph_map,project,List.length_flatten,List.map_map]
  simp [Function.comp_def,key_size]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- CatalogueBounds
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
open StaticRank S2 S2b PairedStaticRectangles ErrataCosts MajorityReference EqualDepth
theorem node_space_bound {K j n L : ℕ}
    (hk : K ≤ 4*L) (hd : depth n ≤ 10*L) :
    nodeSpace K j n ≤ 2400*L*n := by
  have hl : 0 < L := by unfold depth at hd;omega
  unfold nodeSpace
  split
  · omega
  have hn : 1 ≤ n := by omega
  have hnl := Nat.mul_le_mul_left n (show 1 ≤ L from hl)
  have hln := Nat.mul_le_mul_left L hn
  have hkn := Nat.mul_le_mul_left n hk
  have hdn := Nat.mul_le_mul_left n hd
  unfold routerSpace vectorStride; split <;>
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at * <;>
    ring_nf at * <;> omega
theorem sum_space_bound {K L : ℕ} (xs : Nodes) (hk : K ≤ 4*L)
    (hd : ∀ key ∈ xs, depth key.2.length ≤ 10*L) :
    (xs.map fun key => nodeSpace K key.1 key.2.length).sum ≤
      2400*L*(xs.map (fun key => key.2.length)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (node_space_bound hk (hd a (by simp)))
      (ih (fun key h => hd key (by simp [h])))
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- CatalogueTotal
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open Fast ErrataBuckets PairedStaticRectangles
variable {N k a w K : ℕ} {db : List Entry}
theorem graph_rows_lt (edit : Bool) (hd : db.length ≤ N) (hk : k ≤ Nat.log 2 N) :
    (labels edit k db).length < 2^(10*depth N) := by
  have ht : depth db.length ≤ depth N := Nat.succ_le_succ (Nat.log_mono_right hd)
  have he : k ≤ depth N := Nat.le_succ_of_le hk
  have hn : db.length < 2^depth N := hd.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have h := (length_bound edit k db).trans (Nat.mul_le_mul_right _ (Assembly.envelope ht he))
  have q := Nat.mul_lt_mul_of_pos_left hn (show 0 < (2:ℕ)^(9*depth N) from by positivity)
  rw [← Nat.pow_add,show 9*depth N+depth N=10*depth N by omega] at q
  exact h.trans_lt q
theorem graph_depth (edit : Bool) (hd : db.length ≤ N) (hk : k ≤ Nat.log 2 N)
    (key : Key) (h : key ∈ graph edit k db) : depth key.2.length ≤ 10*depth N := by
  have one : key.2.length ≤ (labels edit k db).length := by
    rw [← graph_mass]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨key,h,rfl⟩)
  by_cases he : key.2.length = 0
  · simp [depth,he];omega
  exact Nat.log_lt_of_lt_pow he (one.trans_lt (graph_rows_lt edit hd hk))
theorem graph_space (edit : Bool) (hd : db.length ≤ N) (hk : k ≤ Nat.log 2 N)
    (hK : K ≤ 4*depth N) :
    catalogueSpace K (graph edit k db) ≤ 2+2400*depth N*(labels edit k db).length := by
  unfold catalogueSpace
  rw [← graph_mass]
  exact Nat.add_le_add_left (sum_space_bound _ hK (graph_depth edit hd hk)) _
theorem graph_width (edit : Bool) (hd : db.length ≤ N) (hk : k ≤ Nat.log 2 N)
    (hK : K ≤ 4*depth N) (hw : 20 * Nat.clog 2 (N+a+3) ≤ w) :
    catalogueSpace K (graph edit k db) < 2^(w-4) := by
  let e := Nat.clog 2 (N+a+3)
  have hs : N+a+3 ≤ 2^e := Nat.le_pow_clog (by decide) _
  have he : 2 ≤ e := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e ≤ 1 by omega)
    omega
  have ht : depth N ≤ e := by
    by_cases z : N = 0
    · simp [depth,z];omega
    exact Nat.log_lt_of_lt_pow z (by omega)
  have hl := (graph_rows_lt edit hd hk).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.mul_le_mul_left 10 ht))
  have hN := Nat.log_le_self 2 N
  have hd' : depth N ≤ 2^e := by unfold depth;omega
  have hb := Nat.mul_le_mul hd' hl
  rw [← Nat.pow_add] at hb
  change 20*e ≤ w at hw
  have hw' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show e+10*e+12 ≤ w-4 by omega)
  rw [Nat.pow_add _ (e+10*e) 12] at hw'
  have pos : 0 < (2:ℕ)^(e+10*e) := by positivity
  have bound := graph_space edit hd hk hK
  rw [Nat.mul_assoc] at bound
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- Quota
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open StaticErrataOracleIndex.Build (base)
open Dispatch (catalogueSpace graph graph_rows_lt graph_width)
open Fast (depth labels)
open PairedResources (F)
variable {w N a k p : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool}
theorem quota_fits (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db)
    (hw : 20 * Nat.clog 2 (N+a+3) ≤ w)
    (layout : p ≤ base w + quota N k edit C db) :
    p+5 ≤ 3*2^(w-3) := by
  have rows : (entries C db).length ≤ N := by simpa [entries] using hv.2.2.2.1
  have cat := graph_width edit rows hk (K:=volume N) le_rfl hw
  let e := Nat.clog 2 (N+a+3)
  have scale : N+a+3 ≤ 2^e := Nat.le_pow_clog (by decide) _
  have he : 2 ≤ e := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e ≤ 1 by omega)
    omega
  change 20*e ≤ w at hw
  have d : depth N ≤ e := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have total : imageSize edit k C db ≤ 2^(10*e) :=
    (graph_rows_lt edit rows hk).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have n : db.length ≤ 2^(10*e) := hv.2.2.2.1.trans ((show N ≤ 2^e by omega).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  have exp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 10*e+9 ≤ w-4 by omega)
  rw [Nat.pow_add] at exp
  have hbase : base w = 2^(w-4)*4 := by
    unfold base
    rw [show w-2=w-4+2 by omega,Nat.pow_add]
  have ep : (2:ℕ)^(w-3)=2^(w-4)*2 := by rw [show w-3=w-4+1 by omega,Nat.pow_succ]
  unfold quota at layout
  have large : 1 ≤ (2:ℕ)^(10*e) := Nat.one_le_pow _ _ (by decide)
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- GraphTape
section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Dispatch Fast
open StaticErrataOracleIndex.Build (base capacity fit quarters)
variable {w N a k lo : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool}
theorem cursor_fits (w N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) :
    cursor w N k edit C db ≤ base w + quota N k edit C db := by
  unfold cursor firstId firstCell catSize quota;omega
theorem root_address_eq (w N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) :
    rootAddress w N k edit C db = firstCell w db + (if db=[] then 1 else 3) := by
  by_cases empty : db = []
  · subst db
    simp [rootAddress,nodePos,entries]
  have ne : entries C db ≠ [] := by simp [entries,empty]
  have present : ∃ tail, graph edit k (entries C db)=(k,entries C db)::tail := by
    cases k with
    | zero => simp [graph,ne]
    | succ k => simp [graph,depth,walkNodes,ne]
  obtain ⟨tail,eq⟩ := present
  simp [rootAddress,nodePos,eq,ne,empty,beforeKey,spanWords]
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- RawImage
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Dispatch Fast
open StaticErrataOracleIndex.Build (base capacity fit quarters labelCode label_length label_run Cost)
variable {w N a k : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool} {P : OracleProgram} {x : Config w}
theorem install_labels (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db)
    (hw : 20*Nat.clog 2 (N+a+3) ≤ w) (done : RawImage N k edit C db x)
    (code : At P x.pc (labelCode x.pc)) :
    let q := firstId w N k edit C db
    let n := imageSize edit k C db
    ∃ y, Cost P C x y (6*n+11) ∧ y.pc=x.pc+15 ∧
      Built N k edit C db y (q+n) (rootAddress w N k edit C db) (cursor w N k edit C db) := by
  intro q n
  let p := cursor w N k edit C db
  have ep : p=q+n+1+n := rfl
  have lower : base w ≤ q := by unfold q firstId firstCell;omega
  have wide : 5*Nat.clog 2 (N+a+3) ≤ w := by omega
  have cap := capacity hn wide
  have hw' := (fit hn wide).1
  have addr := quota_fits hn hk hv hw (cursor_fits w N k edit C db)
  have room : slotEnd (volume N) (p+5) (limit p N) < 2^(w-1) :=
    slot_capacity (K:=volume N) le_rfl hw addr
  have cp : p<2^(w-1) := by unfold slotEnd limit at room;omega
  obtain ⟨y,cost,pc,s,m,endPtr,count,vec,keep⟩ :=
    label_run C code (by omega) (by omega : 128 ≤ q) (by omega : q+1+2*n < 2^(w-1))
      done.one done.zero done.start done.root done.count
  have fix (i : ℕ) (hi : base w ≤ i) (top : i<q+n) : y.mem i=x.mem i := keep i (by omega)
  refine ⟨y,cost,pc,?_,?_,?_,s,m,endPtr,by omega,show q+n+1+n ≤ p from ep.ge,addr,count,
    ?_,?_,?_⟩
  · unfold Reg;rw [keep 40 (by omega)];exact done.num
  · unfold Reg;rw [keep 44 (by omega)];exact done.one
  · unfold Reg;rw [keep 45 (by omega)];exact done.zero
  · intro i hi
    have h : i < n := hi
    refine ⟨q+i,by omega,show q+i<p by omega,vec i h,?_⟩
    unfold Reg;rw [fix _ (by omega) (by omega)]
    exact done.ids i hi
  · intro j l r
    change p ≤ j at l
    rw [keep j (by omega)]
    exact done.blank _ l (r.trans room)
  · obtain ⟨xs,⟨size,_,ok⟩,placed⟩ := done.catalogue
    apply ok
    intro i hi
    have bound : firstCell w db + i < q := by unfold q firstId;omega
    rw [fix _ (by unfold firstCell;omega) (by omega)]
    exact placed i hi
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- Writer
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast (depth)
open StaticErrataOracleIndex.Build (base Staged Cost labelCode label_length)
variable {b f d : ℕ}
def Writer (core : OracleProgram) (d b f : ℕ) :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ (P : OracleProgram), StaticErrataOracleIndex.Build.At P 40 core →
    ∀ y : Config w, Staged N k edit C db 40 y →
    ∃ x : Config w, Cost P C y x (b*quota N k edit C db*(depth N)^f) ∧
      x.pc=40+core.length ∧ RawImage N k edit C db x
def withLabels (core : OracleProgram) := core ++ labelCode (40+core.length)
theorem charge_ids (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) (b f : ℕ) :
    b*quota N k edit C db*(depth N)^f + (6*imageSize edit k C db+11) ≤
    (b+2)*quota N k edit C db*(depth N)^f := by
  have factor : 1 ≤ (depth N)^f := Nat.one_le_pow _ _ (by unfold depth;omega)
  have extra := Nat.mul_le_mul_left (2*quota N k edit C db) factor
  have size : 6*imageSize edit k C db+11 ≤ 2*quota N k edit C db := by unfold quota;omega
  rw [Nat.add_mul b 2,Nat.add_mul]
  omega
theorem graph_of_writer {core : OracleProgram} (hd : 20 ≤ d) (writer : Writer core d b f) :
    BuildGraph (withLabels core) d (b+2) f := by
  intro N a k edit C db hn hk hv w hw P placed y staged
  obtain ⟨x,path,pc,output⟩ := writer N a k edit C db hn hk hv w hw P placed.left y staged
  have wide := (Nat.mul_le_mul_right _ hd).trans hw
  have tail : At P x.pc (labelCode x.pc) := by rw [pc];exact placed.right
  obtain ⟨z,done,stop,built⟩ := install_labels hn hk hv wide output tail
  refine ⟨z,(path.seq done).weaken (charge_ids _ _ _ _ _ _ _),?_,_,_,_,cursor_fits w N k edit C db,fun _ => built⟩
  rw [stop,pc,withLabels,List.length_append,label_length];omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- EmptyCode
section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w q : ℕ} {P : OracleProgram} {x : Config w}
def noRows : OracleProgram := [
  .word (.add 58 44 44),
  .word (.add 58 58 58),
  .word (.add 58 58 58),
  .word (.add 58 58 58),
  .word (.add 58 58 58),
  .word (.add 58 58 58),
  .word (.add 58 46 58),
  .word (.add 53 58 44),
  .word (.add 55 45 45)]
theorem noRows_run (c : Corpus) (code : At P x.pc noRows)
    (room : q+66<2^w)
    (r44 : (x.mem 44).toNat=1)
    (r45 : (x.mem 45).toNat=0)
    (r46 : (x.mem 46).toNat=q+1)
    : ∃ y, Cost P c x y 9 ∧ y.pc=x.pc+9 ∧
      (y.mem 58).toNat=q+65 ∧
      (y.mem 53).toNat=q+66 ∧
      (y.mem 55).toNat=0 ∧
      ∀ i, i≠58 → i≠53 → i≠55 → y.mem i=x.mem i := by
  have pc1 : P[x.pc]?=some (.word (.add 58 44 44)) := by
    exact code.hd
  obtain ⟨x1,e1,g1⟩ := add c (n:=2) pc1 (by rw [r44] <;> omega) (by omega)
  have pc2 : P[x1.pc]?=some (.word (.add 58 58 58)) := by
    rw [g1.pc]
    exact code.tail.hd
  obtain ⟨x2,e2,g2⟩ := add c (n:=4) pc2 (by rw [g1.val] <;> omega) (by omega)
  have pc3 : P[x2.pc]?=some (.word (.add 58 58 58)) := by
    rw [g2.pc, g1.pc]
    exact code.tail.tail.hd
  obtain ⟨x3,e3,g3⟩ := add c (n:=8) pc3 (by rw [g2.val] <;> omega) (by omega)
  have pc4 : P[x3.pc]?=some (.word (.add 58 58 58)) := by
    rw [g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.hd
  obtain ⟨x4,e4,g4⟩ := add c (n:=16) pc4 (by rw [g3.val] <;> omega) (by omega)
  have pc5 : P[x4.pc]?=some (.word (.add 58 58 58)) := by
    rw [g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.hd
  obtain ⟨x5,e5,g5⟩ := add c (n:=32) pc5 (by rw [g4.val] <;> omega) (by omega)
  have pc6 : P[x5.pc]?=some (.word (.add 58 58 58)) := by
    rw [g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.hd
  obtain ⟨x6,e6,g6⟩ := add c (n:=64) pc6 (by rw [g5.val] <;> omega) (by omega)
  have pc7 : P[x6.pc]?=some (.word (.add 58 46 58)) := by
    rw [g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x7,e7,g7⟩ := add c (n:=q+65) pc7 (by rw [g6.same 46 (by decide), g5.same 46 (by decide), g4.same 46 (by decide), g3.same 46 (by decide), g2.same 46 (by decide), g1.same 46 (by decide), r46, g6.val] <;> omega) (by omega)
  have pc8 : P[x7.pc]?=some (.word (.add 53 58 44)) := by
    rw [g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x8,e8,g8⟩ := add c (n:=q+66) pc8 (by rw [g7.val, g7.same 44 (by decide), g6.same 44 (by decide), g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc9 : P[x8.pc]?=some (.word (.add 55 45 45)) := by
    rw [g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x9,e9,g9⟩ := add c (n:=0) pc9 (by rw [g8.same 45 (by decide), g7.same 45 (by decide), g6.same 45 (by decide), g5.same 45 (by decide), g4.same 45 (by decide), g3.same 45 (by decide), g2.same 45 (by decide), g1.same 45 (by decide), r45] <;> omega) (by omega)
  refine ⟨_, (((((((((e1.cost g1.inp).seq (e2.cost g2.inp)).seq (e3.cost g3.inp)).seq (e4.cost g4.inp)).seq (e5.cost g5.inp)).seq (e6.cost g6.inp)).seq (e7.cost g7.inp)).seq (e8.cost g8.inp)).seq (e9.cost g9.inp)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
  · rw [g9.same 58 (by decide), g8.same 58 (by decide), g7.val]
  · rw [g9.same 53 (by decide), g8.val]
  · rw [g9.val]
  · intro i h58 h53 h55
    rw [g9.same _ h55, g8.same _ h53, g7.same _ h58, g6.same _ h58, g5.same _ h58, g4.same _ h58, g3.same _ h58, g2.same _ h58, g1.same _ h58]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Dispatch Fast Native
open StaticErrataOracleIndex.Build (base capacity fit quarters)
variable {w N a k : ℕ} {C : Corpus} {edit : Bool}
theorem graph_empty (edit : Bool) (k : ℕ) : graph edit k []=[] := by
  cases k <;> simp [graph,depth,walkNodes]
theorem tables_empty (edit : Bool) (k : ℕ) : tables edit k []=[] := by
  cases k <;> simp [tables,depth,tableWalk]
theorem encoded_empty (hn : 2 ≤ N) (hw : 20*Nat.clog 2 (N+a+3) ≤ w)
    (edit : Bool) (k : ℕ) (C : Corpus) : Encoded w N k edit C [] [0,0] := by
  have wide : 5*Nat.clog 2 (N+a+3) ≤ w := by omega
  have cap := capacity hn wide
  have half := (quarters (fit hn wide).1).2
  let l := firstCell w []
  have le : l = base w + 64 := rfl
  have root : rootAddress w N k edit C [] = l+1 := by rw [root_address_eq];rfl
  have cs : catSize N k edit C []=2 := by simp [catSize,entries,graph_empty,catalogueSpace]
  have lab : imageSize edit k C []=0 := by simp [imageSize,entries,labels,tables_empty]
  have ptr : cursor w N k edit C []=l+3 := by rw [cursor,firstId,lab,cs]
  refine ⟨cs.symm,by intro i hi;simp at hi;subst i;positivity,?_⟩
  intro x tape
  rw [root,ptr]
  let dir : Directory := fun j rows u v => j=k ∧ rows=[] ∧ u=l+1 ∧ v=0
  refine ⟨dir,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  rintro j rows addr off ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨by omega,by omega,?_⟩
  intro cells eq
  have flat : flatRecord (rootArena N j (l+3) edit C [] x dir) cells [] (l+1) 0 := by
    refine ⟨?_,fun h => False.elim (h rfl),?_,[],?_,?_,by simp [Leaf.Short]⟩
    · rw [Nat.add_sub_cancel,eq _ (by omega) (by omega)]
      exact tape 0 (by decide)
    · simp [rootArena,entries,tables_empty,locate]
    · refine ⟨by omega,show l+1+0 < _ by omega,?_,by simp⟩
      unfold heapRegs
      rw [eq _ (by omega) (by omega)]
      exact tape 1 (by decide)
    · exact (List.Perm.eq_nil (S2b.sortRows_perm [])).symm
  cases j <;> exact flat
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- EmptyRun
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast
open StaticErrataOracleIndex.Build (base capacity fit quarters Cost Staged noRows noRows_run metadata)
variable {w N a k b i : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool} {P : OracleProgram} {x y : Config w}
theorem staged_branch (upper : 128 ≤ base w) (st : Staged N k edit C db i x) (path : Cost P C x y 2)
    (pc : y.pc=b) (keep : ∀ r, r≠70 → y.mem r=x.mem r) : Staged N k edit C db b y := by
  obtain ⟨_,_,run⟩ := path.ev
  refine ⟨pc,path.inp.trans st.inp,run.out.trans st.out,?_,?_,?_,?_,?_,?_,?_,st.room,st.small,?_,?_,?_,?_⟩
  · rw [keep _ (by decide),st.Nval]
  · rw [keep _ (by decide),st.kval]
  · rw [keep _ (by decide),st.mode]
  · rw [keep _ (by decide),st.unit]
  · rw [keep _ (by decide),st.zero]
  · rw [keep _ (by decide),st.stop]
  · rw [keep _ (by decide),st.count]
  ·
    exact (congrArg BitVec.toNat (keep _ (by unfold metadata;omega))).trans st.size
  · intro j hj
    rw [keep _ (by unfold metadata;omega),st.vector _ hj]
  · intro j hj
    obtain ⟨v,t⟩ := st.row j hj
    exact ⟨(congrArg BitVec.toNat (keep _ (by omega))).trans v,
      t.frame (fun l hl => congrArg BitVec.toNat (keep _ (by omega)))⟩
  · intro j hj dis
    rw [keep j (by omega),st.blank _ hj dis]
theorem empty_run (hn : 2 ≤ N) (hw : 20*Nat.clog 2 (N+a+3) ≤ w)
    (st : Staged N k edit C [] i x) (code : At P i noRows) :
    ∃ y, Cost P C x y 9 ∧ y.pc=i+9 ∧ RawImage N k edit C [] y := by
  have wide : 5*Nat.clog 2 (N+a+3) ≤ w := by omega
  have cap := capacity hn wide
  have full := (quarters (fit hn wide).1).1
  have input : At P x.pc noRows := by rw [st.pc];exact code
  obtain ⟨z,path,pc,root,src,cnt,keep⟩ :=
    noRows_run C input (by omega : base w+66<2^w) st.unit st.zero (by simpa [metadata] using st.stop)
  have blank (j : ℕ) (h : base w+1≤ j) : z.mem j=0 := by
    rw [keep _ (by omega) (by omega) (by omega),st.blank _ (by omega) (.inr (by simpa [metadata] using h))]
  have cs : catSize N k edit C []=2 := by simp [catSize,entries,graph_empty,Dispatch.catalogueSpace]
  have lab : imageSize edit k C []=0 := by simp [imageSize,entries,labels,tables_empty]
  have lo : firstCell w []=base w+64 := rfl
  have fs : firstId w N k edit C []=base w+66 := by rw [firstId,lo,cs]
  have rp : rootAddress w N k edit C []=base w+65 := by rw [root_address_eq,lo];rfl
  refine ⟨z,path,pc.trans (by rw [st.pc]),?_,?_,?_,?_,?_,?_,⟨[0,0],encoded_empty hn hw edit k C,?_⟩,?_,?_⟩
  · unfold Reg;rw [keep _ (by decide) (by decide) (by decide),st.Nval]
  · unfold Reg;rw [keep _ (by decide) (by decide) (by decide),st.unit]
  · unfold Reg;rw [keep _ (by decide) (by decide) (by decide),st.zero]
  · rw [fs];exact src
  · rw [lab];exact cnt
  · rw [rp];exact root
  · intro j hj
    rw [blank _ (by omega)]
    have hh : j<2 := hj
    interval_cases j <;> rfl
  · intro j hj
    change j < imageSize edit k C [] at hj
    omega
  · intro j left _
    rw [cursor,fs] at left
    exact blank j (by omega)
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- Nonempty
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast (depth)
open StaticErrataOracleIndex.Build (base fit quarters capacity Cost Staged branch log_branch noRows jump)
variable {w N a k b d f : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool} {P : OracleProgram} {x y : Config w}
def NonemptyWriter (core : OracleProgram) (d b f : ℕ) :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db → db ≠ [] →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ (P : OracleProgram), StaticErrataOracleIndex.Build.At P 42 core →
    ∀ y : Config w, Staged N k edit C db 42 y →
    ∃ x : Config w, Cost P C y x (b*quota N k edit C db*(depth N)^f) ∧
      x.pc=42+core.length ∧ RawImage N k edit C db x
def emptyCase (core : OracleProgram) :=
  branch 51 44 (43+core.length) ++ (core ++ (.word (.jmp (52+core.length)) :: noRows))
theorem emptyCase_length (core : OracleProgram) : (emptyCase core).length=core.length+12 := by
  have l : noRows.length=9 := rfl
  simp only [emptyCase,branch,List.length_append,List.length_cons,List.length_nil,l];omega
theorem extra_ticks (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) (b f : ℕ) :
    11+b*quota N k edit C db*(depth N)^f ≤
    (b+1)*quota N k edit C db*(depth N)^f := by
  have factor : 1 ≤ (depth N)^f := Nat.one_le_pow _ _ (by unfold depth;omega)
  have extra := Nat.mul_le_mul_left (quota N k edit C db) factor
  have size : 11 ≤ quota N k edit C db := by unfold quota;omega
  rw [Nat.add_mul b 1,Nat.add_mul,Nat.one_mul]
  omega
theorem writer_of_nonempty {core : OracleProgram} (hd : 20 ≤ d)
    (make : NonemptyWriter core d b f) : Writer (emptyCase core) d (b+1) f := by
  intro N a k edit C db hn hk hv w hw P installed x staged
  have wide := (Nat.mul_le_mul_right _ hd).trans hw
  have width : 5*Nat.clog 2 (N+a+3) ≤ w := by omega
  have cap := capacity hn width
  have hw' := (fit hn width).1
  have half := (quarters hw').2
  have n := hv.2.2.2.1
  have start : At P x.pc (branch 51 44 (43+core.length)) := by rw [staged.pc];exact installed.left
  obtain ⟨y,first,keep,pc⟩ := log_branch C start (by omega)
    (by rw [staged.count];omega) (by rw [staged.unit];omega)
  rw [staged.pc,staged.count,staged.unit] at pc
  have extra := extra_ticks N k edit C db b f
  by_cases empty : db=[]
  · subst db
    rw [if_pos (by decide)] at pc
    have head : At P (43+core.length) noRows := by
      rw [show 43+core.length = 40+2+core.length+1 by omega]
      exact installed.right.right.tail
    obtain ⟨z,last,stop,output⟩ :=
      empty_run hn wide (staged_branch (by omega) staged first pc keep) head
    exact ⟨z,(first.seq last).weaken (by omega),by rw [stop,emptyCase_length];omega,output⟩
  · have pos := List.length_pos_of_ne_nil empty
    rw [if_neg (by omega)] at pc
    obtain ⟨z,last,stop,output⟩ := make N a k edit C db hn hk hv empty w hw P installed.right.left y
      (staged_branch (by omega) staged first pc keep)
    have atExit : P[z.pc]? = some (.word (.jmp (52+core.length))) := by
      rw [stop];exact installed.right.right.hd
    let q := {z with pc:=52+core.length}
    have done : Cost P C z q 1 := (jump C atExit).cost rfl
    refine ⟨q,((first.seq last).seq done).weaken (by omega),?_,?_⟩
    · change 52+core.length = _
      rw [emptyCase_length];omega
    · exact ⟨output.num,output.one,output.zero,output.start,output.count,output.root,
        output.catalogue,output.ids,output.blank⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- QueueRegs
section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w q m n N : ℕ} {P : OracleProgram} {x : Config w}
def countSetup : OracleProgram := [
  .word (.add 59 40 45),
  .word (.add 40 51 45),
  .word (.add 62 44 44),
  .word (.add 63 44 45)]
theorem countSetup_run (c : Corpus) (code : At P x.pc countSetup)
    (fit : N+2<2^w) (ok : n ≤ N)
    (r40 : (x.mem 40).toNat=N)
    (r44 : (x.mem 44).toNat=1)
    (r45 : (x.mem 45).toNat=0)
    (r51 : (x.mem 51).toNat=n)
    : ∃ y, Cost P c x y 4 ∧ y.pc=x.pc+4 ∧
      (y.mem 40).toNat=n ∧
      (y.mem 59).toNat=N ∧
      (y.mem 62).toNat=2 ∧
      (y.mem 63).toNat=1 ∧
      ∀ i, i≠59 → i≠40 → i≠62 → i≠63 → y.mem i=x.mem i := by
  have pc1 : P[x.pc]?=some (.word (.add 59 40 45)) := by
    exact code.hd
  obtain ⟨x1,e1,g1⟩ := add c (n:=N) pc1 (by rw [r40, r45] <;> omega) (by omega)
  have pc2 : P[x1.pc]?=some (.word (.add 40 51 45)) := by
    rw [g1.pc]
    exact code.tail.hd
  obtain ⟨x2,e2,g2⟩ := add c (n:=n) pc2 (by rw [g1.same 51 (by decide), r51, g1.same 45 (by decide), r45] <;> omega) (by omega)
  have pc3 : P[x2.pc]?=some (.word (.add 62 44 44)) := by
    rw [g2.pc, g1.pc]
    exact code.tail.tail.hd
  obtain ⟨x3,e3,g3⟩ := add c (n:=2) pc3 (by rw [g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc4 : P[x3.pc]?=some (.word (.add 63 44 45)) := by
    rw [g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.hd
  obtain ⟨x4,e4,g4⟩ := add c (n:=1) pc4 (by rw [g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44, g3.same 45 (by decide), g2.same 45 (by decide), g1.same 45 (by decide), r45] <;> omega) (by omega)
  refine ⟨_, ((((e1.cost g1.inp).seq (e2.cost g2.inp)).seq (e3.cost g3.inp)).seq (e4.cost g4.inp)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g4.pc, g3.pc, g2.pc, g1.pc]
  · rw [g4.same 40 (by decide), g3.same 40 (by decide), g2.val]
  · rw [g4.same 59 (by decide), g3.same 59 (by decide), g2.same 59 (by decide), g1.val]
  · rw [g4.same 62 (by decide), g3.val]
  · rw [g4.val]
  · intro i h59 h40 h62 h63
    rw [g4.same _ h63, g3.same _ h62, g2.same _ h40, g1.same _ h59]
def headSetup : OracleProgram := [
  .word (.add 40 59 45),
  .word (.sub 64 46 51),
  .word (.sub 64 64 44),
  .word (.add 61 51 51),
  .word (.add 62 61 61),
  .word (.add 62 62 61),
  .word (.sub 62 64 62),
  .word (.add 61 62 62),
  .word (.add 61 61 62),
  .word (.add 29 61 45)]
theorem headSetup_run (c : Corpus) (code : At P x.pc headSetup)
    (room : q+7*n+1<2^w) (fit : 3*q+5<2^w) (size : N<2^w)
    (r44 : (x.mem 44).toNat=1)
    (r45 : (x.mem 45).toNat=0)
    (r46 : (x.mem 46).toNat=q+7*n+1)
    (r51 : (x.mem 51).toNat=n)
    (r59 : (x.mem 59).toNat=N)
    : ∃ y, Cost P c x y 10 ∧ y.pc=x.pc+10 ∧
      (y.mem 40).toNat=N ∧
      (y.mem 64).toNat=q+6*n ∧
      (y.mem 61).toNat=3*q ∧
      (y.mem 29).toNat=3*q ∧
      ∀ i, i≠40 → i≠64 → i≠61 → i≠62 → i≠29 → y.mem i=x.mem i := by
  have pc1 : P[x.pc]?=some (.word (.add 40 59 45)) := by
    exact code.hd
  obtain ⟨x1,e1,g1⟩ := add c (n:=N) pc1 (by rw [r59, r45] <;> omega) (by omega)
  have pc2 : P[x1.pc]?=some (.word (.sub 64 46 51)) := by
    rw [g1.pc]
    exact code.tail.hd
  obtain ⟨x2,e2,g2⟩ := sub c (n:=q+6*n+1) pc2 (by rw [g1.same 46 (by decide), r46, g1.same 51 (by decide), r51] <;> omega)
  have pc3 : P[x2.pc]?=some (.word (.sub 64 64 44)) := by
    rw [g2.pc, g1.pc]
    exact code.tail.tail.hd
  obtain ⟨x3,e3,g3⟩ := sub c (n:=q+6*n) pc3 (by rw [g2.val, g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega)
  have pc4 : P[x3.pc]?=some (.word (.add 61 51 51)) := by
    rw [g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.hd
  obtain ⟨x4,e4,g4⟩ := add c (n:=2*n) pc4 (by rw [g3.same 51 (by decide), g2.same 51 (by decide), g1.same 51 (by decide), r51] <;> omega) (by omega)
  have pc5 : P[x4.pc]?=some (.word (.add 62 61 61)) := by
    rw [g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.hd
  obtain ⟨x5,e5,g5⟩ := add c (n:=4*n) pc5 (by rw [g4.val] <;> omega) (by omega)
  have pc6 : P[x5.pc]?=some (.word (.add 62 62 61)) := by
    rw [g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.hd
  obtain ⟨x6,e6,g6⟩ := add c (n:=6*n) pc6 (by rw [g5.val, g5.same 61 (by decide), g4.val] <;> omega) (by omega)
  have pc7 : P[x6.pc]?=some (.word (.sub 62 64 62)) := by
    rw [g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x7,e7,g7⟩ := sub c (n:=q) pc7 (by rw [g6.same 64 (by decide), g5.same 64 (by decide), g4.same 64 (by decide), g3.val, g6.val] <;> omega)
  have pc8 : P[x7.pc]?=some (.word (.add 61 62 62)) := by
    rw [g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x8,e8,g8⟩ := add c (n:=2*q) pc8 (by rw [g7.val] <;> omega) (by omega)
  have pc9 : P[x8.pc]?=some (.word (.add 61 61 62)) := by
    rw [g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x9,e9,g9⟩ := add c (n:=3*q) pc9 (by rw [g8.val, g8.same 62 (by decide), g7.val] <;> omega) (by omega)
  have pc10 : P[x9.pc]?=some (.word (.add 29 61 45)) := by
    rw [g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x10,e10,g10⟩ := add c (n:=3*q) pc10 (by rw [g9.val, g9.same 45 (by decide), g8.same 45 (by decide), g7.same 45 (by decide), g6.same 45 (by decide), g5.same 45 (by decide), g4.same 45 (by decide), g3.same 45 (by decide), g2.same 45 (by decide), g1.same 45 (by decide), r45] <;> omega) (by omega)
  refine ⟨_, ((((((((((e1.cost g1.inp).seq (e2.cost g2.inp)).seq (e3.cost g3.inp)).seq (e4.cost g4.inp)).seq (e5.cost g5.inp)).seq (e6.cost g6.inp)).seq (e7.cost g7.inp)).seq (e8.cost g8.inp)).seq (e9.cost g9.inp)).seq (e10.cost g10.inp)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
  · rw [g10.same 40 (by decide), g9.same 40 (by decide), g8.same 40 (by decide), g7.same 40 (by decide), g6.same 40 (by decide), g5.same 40 (by decide), g4.same 40 (by decide), g3.same 40 (by decide), g2.same 40 (by decide), g1.val]
  · rw [g10.same 64 (by decide), g9.same 64 (by decide), g8.same 64 (by decide), g7.same 64 (by decide), g6.same 64 (by decide), g5.same 64 (by decide), g4.same 64 (by decide), g3.val]
  · rw [g10.same 61 (by decide), g9.val]
  · rw [g10.val]
  · intro i h40 h64 h61 h62 h29
    rw [g10.same _ h29, g9.same _ h61, g8.same _ h61, g7.same _ h62, g6.same _ h62, g5.same _ h62, g4.same _ h61, g3.same _ h64, g2.same _ h64, g1.same _ h40]
variable {b s : ℕ}
theorem count_run (c : Corpus) (code : At P b (logLoop b)) (hw : 1 ≤ w)
    (pc : x.pc=b) (pos : 0<n) (small : n+2<2^(w-1))
    (fit : s+Nat.log 2 n < 2^w) (num : (x.mem 40).toNat=n) (counter : (x.mem 63).toNat=s)
    (two : (x.mem 62).toNat=2) (one : (x.mem 44).toNat=1) :
    ∃ y, Cost P c x y (5*Nat.log 2 n+2) ∧ y.pc=b+5 ∧ (y.mem 63).toNat=s+Nat.log 2 n ∧
      ∀ j, (j≠40 ∧ j≠63 ∧ j≠70) → y.mem j=x.mem j := by
  induction n using Nat.strong_induction_on generalizing x s with
  | h n ih =>
    have start : At P x.pc (branch 40 62 (b+5)) := by rw [pc];exact code.left
    obtain ⟨y,branchPath,same,dest⟩ := log_branch c start hw (by omega) (by omega)
    rw [num,two,pc] at dest
    by_cases stop : n<2
    · rw [if_pos stop] at dest
      have l : Nat.log 2 n = 0 := by rw [show n=1 by omega];decide
      refine ⟨y,branchPath.weaken (by omega),dest,?_,fun i hi => same i (by omega)⟩
      rw [same 63 (by decide),counter,l];omega
    rw [if_neg stop] at dest
    have d : Nat.log 2 (n/2)+1 = Nat.log 2 n := by
      have := Nat.log_pos (b:=2) (by decide) (show 2≤n by omega)
      rw [Nat.log_div_base];omega
    have step : P[y.pc]? = some (.word (.udiv 40 40 62)) := by rw [dest];exact code.right.hd
    obtain ⟨z,next,rz⟩ := divide c (t:=n/2) step
      (by rw [same _ (by decide),same _ (by decide),num,two])
    have step2 : P[z.pc]? = some (.word (.add 63 63 44)) := by
      rw [rz.pc,dest];exact code.right.tail.hd
    obtain ⟨u,inc,ru⟩ := add c (n:=s+1) step2
      (by rw [rz.same _ (by decide),rz.same _ (by decide),same _ (by decide),
        same _ (by decide),counter,one]) (by omega)
    have step3 : P[u.pc]? = some (.word (.jmp b)) := by
      rw [ru.pc,rz.pc,dest];exact code.right.tail.tail.hd
    let v := {u with pc:=b}
    have back : Cost P c u v 1 := (jump c step3).cost rfl
    have keep (i : ℕ) (h1 : i≠40) (h2 : i≠63) (h3 : i≠70) : v.mem i=x.mem i :=
      (ru.same i h2).trans ((rz.same i h1).trans (same i h3))
    obtain ⟨q,last,qpc,out,frame⟩ := ih (n/2) (by omega) (x:=v) (s:=s+1) rfl
      (by omega) (by omega) (by omega) (by unfold v; simp only;rw [ru.same _ (by decide),rz.val])
      ru.val (by rw [keep _ (by decide) (by decide) (by decide),two])
      (by rw [keep _ (by decide) (by decide) (by decide),one])
    have path := (((branchPath.seq (next.cost rz.inp)).seq (inc.cost ru.inp)).seq back).seq last
    exact ⟨q,path.weaken (by omega),qpc,by omega,fun i hi =>
      (frame i hi).trans (keep i (by omega) (by omega) (by omega))⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- JobForest
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open Dispatch Fast ErrataBuckets WeightedGroups GroupRouting
def serial (edit : Bool) : Job → Dispatch.Nodes
  | (_,0,db) => graph edit 0 db
  | (f,k+1,db) => walkNodes edit k (graph edit k) f db
def forest (edit : Bool) (pending : List Job) := pending.flatMap (serial edit)
theorem serial_root (edit : Bool) (k : ℕ) (db : List Entry) :
    serial edit (root (k,db)) = graph edit k db := by
  cases k <;> simp [root,serial,graph]
theorem flatten_tree (pack : Piece → Dispatch.Nodes) (leaf : Item → Dispatch.Nodes)
    (t : Tree) (g : Key → Dispatch.Nodes) :
    (enumerateTree pack leaf t).flatMap g =
    enumerateTree (fun p => (pack p).flatMap g) (fun i => (leaf i).flatMap g) t := by
  induction t with
  | empty => rfl
  | node a x b ia ib => simp only [enumerateTree,List.flatMap_append,ia,ib]
def after (g : Key → Dispatch.Nodes) (fn : Indexer) : Indexer := fun rows => (fn rows).flatMap g
theorem flatten_inner (prev next : Indexer) (db : List Entry) (g : Key → Dispatch.Nodes) :
    (iplan prev next db).flatMap g = iplan (after g prev) (after g next) db := by
  rw [iplan,flatten_tree,iplan]
  congr 1
  · funext z;simp [ipack,after]
  · funext i;simp only [ileaf,after];split <;> rfl
theorem flatten_outer (edit : Bool) (prev next : Indexer) (db : List Entry)
    (g : Key → Dispatch.Nodes) :
    (oplan edit prev next db).flatMap g = oplan edit (after g prev) (after g next) db := by
  rw [oplan,flatten_tree,oplan]
  congr 1
  · funext z;simp [opack,after]
  · funext i;simp only [oleaf];split
    · exact flatten_inner _ _ _ _
    · rfl
theorem serial_empty (edit : Bool) (j : Job) (bad : ¬Live j) : serial edit j = [] := by
  rcases j with ⟨f,k,db⟩
  simp only [Live] at bad
  cases k with
  | zero =>
    have e : db=[] := by by_contra h;exact bad ⟨h,Or.inl rfl⟩
    simp [serial,graph,e]
  | succ k =>
    cases f with
    | zero => simp [serial,walkNodes]
    | succ f =>
      have e : db=[] := by by_contra h;exact bad ⟨h,Or.inr (Nat.succ_pos _)⟩
      simp [serial,walkNodes,e]
theorem forest_step (edit : Bool) {j : Job} (live : Live j) :
    serial edit j = j.2 :: forest edit (jobs edit j) := by
  rcases j with ⟨f,k,db⟩
  obtain ⟨hne,hpos⟩ := live
  change db ≠ [] at hne
  change k = 0 ∨ 0 < f at hpos
  cases k with
  | zero => simp [serial,jobs,graph,hne,forest]
  | succ k =>
    cases f with
    | zero => omega
    | succ f =>
      let g := fun key => serial edit (spawn f k key)
      have prev : after g (emit 1 k) = graph edit k := by
        funext rows
        by_cases h : rows=[]
        · subst rows;simp [after,emit,graph_empty]
        simp [after,emit,g,h,spawn,serial_root]
      have next : after g (emit f (k+1)) = walkNodes edit k (graph edit k) f := by
        funext rows
        cases f with
        | zero => simp [after,emit,walkNodes]
        | succ f => by_cases z : rows=[] <;> simp [after,emit,g,spawn,serial,walkNodes,z]
      rw [serial,walkNodes,if_neg hne,jobs,forest,List.flatMap_map]
      rw [flatten_outer,prev,next]
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- JobQueue
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Dispatch Fast ErrataBuckets
open StaticErrataOracleIndex.Build (base)
theorem active_iff (j : Job) : active j=true ↔ Live j := by
  simp [active,Live]
theorem forest_filter (edit : Bool) (todo : List Job) :
    forest edit (todo.filter active) = forest edit todo := by
  induction todo with
  | nil => rfl
  | cons j todo ih =>
    rw [List.filter_cons]
    split
    · simp only [forest,List.flatMap_cons] at ih ⊢; rw [ih]
    · rename_i h
      rw [ih,forest,forest,List.flatMap_cons,serial_empty edit j ((active_iff j).not.mp h),List.nil_append]
theorem preorder (edit : Bool) {j : Job} (live : Live j) (todo : List Job) :
    forest edit (j::todo) = j.2 :: forest edit (expand edit j ++ todo) := by
  have eq : forest edit (expand edit j ++ todo) = forest edit (jobs edit j) ++ forest edit todo := by
    unfold expand
    rw [forest,List.flatMap_append]
    exact congrArg (fun xs => xs ++ forest edit todo) (forest_filter edit (jobs edit j))
  rw [eq,forest,List.flatMap_cons,forest_step edit live,List.cons_append]
  rfl
def charge (xs : Dispatch.Nodes) := (xs.map fun key => key.2.length).sum
theorem charge_graph (edit : Bool) (k : ℕ) (db : List Entry) :
    charge (graph edit k db) = (labels edit k db).length := graph_mass edit k db
theorem charge_step (edit : Bool) {j : Job} (live : Live j) (todo : List Job) :
    charge (forest edit (j::todo)) =
    j.2.2.length + charge (forest edit (expand edit j ++ todo)) := by
  rw [preorder edit live];simp [charge]
theorem chain_frame {w : ℕ} {m z : Heap w}
    (keep : ∀ i, 3*base w ≤ i → i < 3*base w+2^(w-4) → z i=m i) (u : ℕ) (todo : List Job) :
    chain m u todo → chain z u todo := by
  induction todo generalizing u with
  | nil => exact id
  | cons j todo ih =>
    rintro ⟨live,low,room,a,b,c,v,t⟩
    refine ⟨live,low,room,?_,?_,?_,?_,?_⟩ <;> rw [keep _ (by omega) (by omega)]
    exact a
    exact b
    exact c
    exact v
    exact ih _ t
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- Pop
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Native
open Dispatch (Heap)
open StaticErrataOracleIndex.Build (base quarters Cost Span At jump load)
variable {w b exit : ℕ} {P : OracleProgram} {x y : Config w}
  {j : Job} {todo : List Job}
def next (b exit : ℕ) : OracleProgram :=
  [.word (.bltz 29 (b+2)),.word (.jmp exit),.word (.load 28 29)]
theorem stop (C : Corpus) (code : StaticErrataOracleIndex.Build.At P b (next b exit)) (pc : x.pc=b)
    (empty : Queue x []) : Cost P C x {x with pc:=exit} 2 := by
  have zero : (x.mem 29).toNat = 0 := empty
  have atPC : P[x.pc]?=some (.word (.bltz 29 (b+2))) := by rw [pc];exact code.hd
  have sign : (x.mem 29).msb=false := by
    rw [Bool.eq_false_iff,ne_eq,BitVec.msb_eq_true_iff_two_mul_ge,zero]
    have : 0 < (2:ℕ)^w := by positivity
    omega
  let u := {x with pc:=x.pc+1}
  have path : Span P C x u 1 := Span.one (s4b_step_bltz_fall _ _ _ _ _ atPC sign)
    (s4b_not_completed_at _ _ _ atPC (by simp)) rfl
  have step : P[u.pc]?=some (.word (.jmp exit)) := by
    change P[x.pc+1]?=_
    rw [pc];exact code.tail.hd
  exact (path.seq (jump C step)).cost rfl
theorem pop (C : Corpus) (code : StaticErrataOracleIndex.Build.At P b (next b exit)) (pc : x.pc=b)
    (hw : 2 ≤ w) (low : 128 ≤ base w) (q : Queue x (j::todo)) :
    ∃ y, Cost P C x y 2 ∧ y.pc=b+3 ∧ Opened y j todo ∧
      ∀ i, i≠28 → y.mem i=x.mem i := by
  have start : P[x.pc]?=some (.word (.bltz 29 (b+2))) := by rw [pc];exact code.hd
  have full := (quarters hw).1
  have upper : 3*base w ≤ (x.mem 29).toNat := q.2.1
  have sign : (x.mem 29).msb=true := BitVec.msb_eq_true_iff_two_mul_ge.mpr (by omega)
  let u := {x with pc:=b+2}
  have path : Span P C x u 1 := Span.one (s4b_step_bltz_taken _ _ _ _ _ start sign)
    (s4b_not_completed_at _ _ _ start (by simp)) rfl
  have step : P[u.pc]?=some (.word (.load 28 29)) := code.tail.tail.hd
  obtain ⟨z,fetch,rz⟩ := load C step rfl rfl
  have keep (i : ℕ) (h : i≠28) : z.mem i=x.mem i := rz.same _ h
  refine ⟨z,(path.seq fetch).cost rz.inp,rz.pc,⟨?_,?_⟩,keep⟩
  · unfold Queue
    rw [keep 29 (by decide)]
    exact chain_frame (fun i hi _ => keep _ (by omega)) _ _ q
  · rw [keep 29 (by decide),keep (x.mem 29).toNat (by omega)]
    exact BitVec.eq_of_toNat_eq rz.val
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- Scheduler
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Dispatch (Heap Key)
open StaticErrataOracleIndex.Build (base Cost At jump)
variable {w b unit : ℕ} {C : Corpus} {P : OracleProgram} {x y : Config w}
  {edit : Bool} {body : OracleProgram}
def loop (b : ℕ) (body : OracleProgram) :=
  next b (endPC b body) ++ (body ++ [.word (.jmp b)])
theorem loop_length (b : ℕ) (body : OracleProgram) : (loop b body).length = body.length+4 := by
  simp only [loop,next,List.length_append,List.length_cons,List.length_nil];omega
theorem run {I : State w} (code : StaticErrataOracleIndex.Build.At P b (loop b body)) (localOps : Local P C edit b unit body I)
    (hw : 2 ≤ w) (low : 128 ≤ base w) (prev : List Key) (todo : List Job)
    (pc : x.pc=b) (q : Queue x todo) (state : I prev todo x.mem) :
    ∃ y, Cost P C x y ((unit+3)*charge (forest edit todo)+2) ∧
      y.pc=endPC b body ∧ Queue y [] ∧ I (prev++forest edit todo) [] y.mem := by
  generalize nEq : charge (forest edit todo) = n
  induction n using Nat.strong_induction_on generalizing x prev todo with
  | h n ih =>
    cases todo with
    | nil =>
      have endRun := stop C code.left pc q
      exact ⟨_,endRun.weaken (by omega),rfl,q,by simpa [forest] using state⟩
    | cons j todo =>
      have live : Live j := q.1
      have positive := List.length_pos_of_ne_nil live.1
      have left := charge_step edit live todo
      obtain ⟨u,head,ptr,openTask,keep⟩ := pop C code.left pc hw low q
      obtain ⟨v,one,here,other,good⟩ := localOps.visit code.right.left prev j todo u ptr openTask
        (localOps.keep state keep)
      have jumpAt : P[v.pc]?=some (.word (.jmp b)) := by rw [here];exact code.right.right.hd
      let z := {v with pc:=b}
      have back : Cost P C v z 1 := (jump C jumpAt).cost rfl
      let rest := expand edit j ++ todo
      obtain ⟨y,path,dest,empty,done⟩ := ih (charge (forest edit rest))
        (by unfold rest;omega) (x:=z) (prev++[j.2]) rest rfl other good rfl
      refine ⟨y,(((head.seq one).seq back).seq path).weaken ?_,dest,empty,?_⟩
      · unfold rest
        rw [←nEq,left,Nat.mul_add,Nat.add_mul unit 3 j.2.2.length]
        omega
      · rw [preorder edit live]
        simpa only [rest,List.append_assoc,List.singleton_append] using done
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- QueueStart
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Fast (depth)
open Assembly.Schedule (Queue root)
variable {w N a k b : ℕ} {C : Corpus} {P : OracleProgram} {x : Config w}
  {db : Dictionary} {edit : Bool}
def startQueue (b : ℕ) :=
  countSetup ++ (logLoop (b+4) ++ (headSetup ++ emit 61 44 [45,63,41,51,64]))
theorem start_length (b : ℕ) : (startQueue b).length=29 := rfl
theorem start_queue (hn : 2 ≤ N) (hv : Valid N a C db) (ne : db ≠ [])
    (hw : 5*Nat.clog 2 (N+a+3) ≤ w)
    (code : At P b (startQueue b)) (st : Staged N k edit C db b x) :
    ∃ y, Cost P C x y (5*Nat.log 2 db.length+26) ∧ y.pc=b+29 ∧ Queued N k edit C db x y := by
  let n := db.length
  have pos : 0<n := List.length_pos_of_ne_nil ne
  have cnt : n≤N := hv.2.2.2.1
  have cap := capacity hn hw
  have hw' := (fit hn hw).1
  obtain ⟨full,half⟩ := quarters hw'
  have ln := Nat.log_le_self 2 n
  have init : At P x.pc countSetup := by rw [st.pc];exact code.left
  obtain ⟨u,first,pc,decN,save,two,start,keep⟩ :=
    countSetup_run C init (by omega : N+2 < 2^w) cnt st.Nval st.unit st.zero st.count
  have logAt : At P (b+4) (logLoop (b+4)) := code.right.left
  obtain ⟨v,second,logPC,out,fix⟩ := count_run C logAt (by omega) (by rw [pc,st.pc]) pos
    (by omega) (s:=1) (by omega) decN start two
    (by rw [keep _ (by omega) (by omega) (by omega) (by omega),st.unit])
  have eq (i : ℕ) (hi : i≠40 ∧ i≠59 ∧ i≠62 ∧ i≠63 ∧ i≠70) : v.mem i=x.mem i :=
    (fix i (by omega)).trans (keep i (by omega) (by omega) (by omega) (by omega))
  have headAt : At P v.pc headSetup := by rw [logPC];exact code.right.right.left
  have ptr : (x.mem 46).toNat=base w+7*n+1 := by
    rw [st.stop,metadata];unfold n;omega
  obtain ⟨z,third,headPC,num,vector,slot,here,frame⟩ :=
    headSetup_run C headAt (by omega : base w+7*n+1<2^w) (by omega) (N:=N) (by omega)
      (by rw [eq _ (by omega),st.unit]) (by rw [eq _ (by omega),st.zero])
      (by rw [eq _ (by omega),ptr]) (by rw [eq _ (by omega)];exact st.count)
      (by rw [fix _ (by omega),save])
  have fixed (i : ℕ) (cond : i=41 ∨ i=42 ∨ i=44 ∨ i=45 ∨ i=51 ∨ 128≤ i) : z.mem i=x.mem i :=
    (frame i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (eq i (by omega))
  have logSize : (z.mem 63).toNat=depth n := by
    rw [frame _ (by omega) (by omega) (by omega) (by omega) (by omega),out,depth];omega
  have putAt : At P z.pc (emit 61 44 [45,63,41,51,64]) := by
    rw [headPC,logPC];exact code.right.right.right
  obtain ⟨y,fourth,done⟩ := emit_run C putAt (by omega : 128 ≤ 3*base w)
    (by simp;omega) (by decide) (by decide) (by decide) (by decide) slot
    (by rw [fixed _ (by omega),st.unit])
  have hold (i : ℕ) (hi : i<128) (h : i≠61) := done.keep i h (Or.inl (by omega))
  have held (i : ℕ) (cond : i=41 ∨ i=42 ∨ i=44 ∨ i=45 ∨ i=51) : y.mem i=x.mem i :=
    (hold _ (by omega) (by omega)).trans (fixed i (by omega))
  have top : (y.mem 29).toNat=3*base w := by rw [hold _ (by omega) (by omega),here]
  have room : 5 ≤ (2:ℕ)^(w-4) := by
    by_contra! bad
    have small : w<7 := by
      by_contra! no
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3≤w-4 by omega)
      omega
    have sm := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show w-2≤4 by omega)
    unfold base at cap;omega
  have size : (entries C db).length=n := List.length_map _
  have path := ((first.seq second).seq third).seq (fourth.cost done.inp)
  refine ⟨y,path.weaken (by simp only [List.length_cons,List.length_nil];unfold n at *;omega),?_,?_,?_,?_,?_,?_,?_,top,done.endPtr,?_,?_,?_,?_⟩
  · rw [done.pc,headPC,logPC];rfl
  · rw [hold _ (by omega) (by omega),num]
  · rw [held _ (by omega),st.kval]
  · rw [held _ (by omega),st.mode]
  · rw [held _ (by omega),st.unit]
  · rw [held _ (by omega),st.zero]
  · rw [held _ (by omega),st.count]
  · rw [hold _ (by omega) (by omega),vector];rfl
  · have data := done.data
    simp only [List.map_cons,List.map_nil,vector] at data
    exact data 4 (by simp)
  · unfold Queue;rw [top]
    have data := done.data
    simp only [List.map_cons,List.map_nil,fixed 45 (by omega),fixed 41 (by omega),
      fixed 51 (by omega),logSize,vector,st.zero,st.kval,st.count] at data
    refine ⟨⟨?_,Or.inr (Nat.succ_pos _)⟩,le_rfl,by omega,?_,data 2 (by simp),?_,?_,data 0 (by simp)⟩
    · change entries C db ≠ [];intro bad;rw [bad] at size;simp at size;omega
    · change _ = depth (entries C db).length
      rw [size];exact data 1 (by simp)
    · change _ = (entries C db).length
      rw [size];exact data 3 (by simp)
    · rw [data 4 (by simp)];simp;omega
  · exact fun i hi bound => (done.keep i (by omega) bound).trans (fixed i (by omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- SchedulerLink
section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Dispatch Fast
open StaticErrataOracleIndex.Build (base capacity fit Cost Staged Queued startQueue start_queue start_length)
variable {w N a k b d f : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool} {P : OracleProgram}
  {x : Config w} {body close : OracleProgram}
def program (body close : OracleProgram) :=
  startQueue 42 ++ (loop 71 body ++ close)
theorem program_length (body close : OracleProgram) :
    (program body close).length = 33+body.length+close.length := by
  rw [program,List.length_append,List.length_append,start_length,loop_length];omega
theorem schedule_cost (hn : 2 ≤ N) (hv : Valid N a C db) (k b f : ℕ) (edit : Bool) :
    (5*Nat.log 2 db.length+26) +
      ((b*(depth N)^f+3)*imageSize edit k C db+2) +
      b*quota N k edit C db*(depth N)^f ≤
    (2*b+4)*quota N k edit C db*(depth N)^f := by
  let q := quota N k edit C db
  let n := imageSize edit k C db
  let r := (depth N)^f
  have units : 1 ≤ r := Nat.one_le_pow _ _ (by unfold depth;omega)
  have scale : 128*(db.length+1)+4*n ≤ q := by unfold q n quota;omega
  have ln := Nat.log_le_self 2 db.length
  have extra := Nat.mul_le_mul_left q units
  have calls := Nat.mul_le_mul_left (b*r) (show n ≤ q by omega)
  change 5*Nat.log 2 db.length+26+((b*r+3)*n+2)+b*q*r ≤ (2*b+4)*q*r
  rw [Nat.add_mul (b*r) 3,Nat.mul_right_comm b r n]
  rw [Nat.mul_right_comm b r n,Nat.mul_right_comm b r q] at calls
  have eq : (2*b+4)*q*r = 2*(b*q*r)+4*(q*r) := by ring
  rw [eq]
  omega
theorem execute {I : State w}
    (hn : 2 ≤ N) (hv : Valid N a C db) (ne : db ≠ []) (hw : 5*Nat.clog 2 (N+a+3) ≤ w)
    (installed : StaticErrataOracleIndex.Build.At P 42 (program body close))
    (st : Staged N k edit C db 42 x) (ops : PerNode body close P N k edit C db b f x I) :
    ∃ z, Cost P C x z ((2*b+4)*quota N k edit C db*(depth N)^f) ∧
      z.pc = 42+(program body close).length ∧ RawImage N k edit C db z := by
  obtain ⟨y,init,ready,queued⟩ := start_queue hn hv ne hw installed.left st
  have code : StaticErrataOracleIndex.Build.At P 71 (loop 71 body) := installed.right.left
  have low := capacity hn hw
  obtain ⟨v,bodyRun,last,empty,done⟩ := run code ops.node (fit hn hw).1 (by omega)
    [] _ ready queued.queue (ops.seed y queued)
  have keys : forest edit [root (k,entries C db)] = graph edit k (entries C db) := by
    simp [forest,serial_root]
  rw [keys,charge_graph] at bodyRun
  rw [keys,List.nil_append] at done
  have closeAt : StaticErrataOracleIndex.Build.At P (endPC 71 body) close := by
    have eq : endPC 71 body = 42+(startQueue 42).length + (loop 71 body).length := by
      rw [start_length,loop_length,endPC];omega
    rw [eq];exact installed.right.right
  obtain ⟨z,finish,pc,image⟩ := ops.finish closeAt v last empty done
  refine ⟨z,((init.seq bodyRun).seq finish).weaken (schedule_cost hn hv k b f edit),?_,image⟩
  rw [pc,endPC,program_length];omega
theorem writer_of_parts (hd : 20 ≤ d) (parts : Parts body close d b f) :
    NonemptyWriter (program body close) d (2*b+4) f := by
  intro N a k ed C db hn hk hv ne w hw P installed x st
  obtain ⟨I,ops⟩ := parts N a k ed C db hn hk hv ne w hw P x st
  exact execute hn hv ne ((Nat.mul_le_mul_right _ (by omega : 5 ≤ d)).trans hw) installed st ops
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

theorem solution :
    ∃ (core : DynApproxIdx.Main.StaticErrataOracleIndex.OracleProgram) (d b f : ℕ),
      20 ≤ d ∧ DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.BuildGraph core d b f := by
  obtain ⟨body, close, d, b, f, hd, pieces⟩ := DynApproxIdx.Main.static_errata_node_and_finalization
  exact ⟨_, d, _, _, hd, DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.graph_of_writer hd
    (DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.writer_of_nonempty hd (DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule.writer_of_parts hd pieces))⟩
