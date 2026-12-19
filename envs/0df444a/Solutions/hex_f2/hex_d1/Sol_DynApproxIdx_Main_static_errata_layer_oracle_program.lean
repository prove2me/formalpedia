-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_layer_oracle_program
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T12:39:42.525285+00:00
-- url     : https://prove2.me/submissions/899eed9d-ef5d-40bc-8468-036458864041
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_3e.hex_5f.Thm_DynApproxIdx_Main_static_errata_fast_layout
import Theorems.hex_ff.hex_62.Thm_DynApproxIdx_Main_static_errata_native_primary
import Theorems.hex_ea.hex_34.Thm_DynApproxIdx_Main_static_errata_descriptor_lce
import Theorems.hex_e5.hex_41.Thm_DynApproxIdx_Main_static_errata_graph_construction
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
theorem toNat_one (hw : 1 < 2 ^ w) : (1 : BitVec w).toNat = 1 := by
  show (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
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
theorem sortRows_pairwise (xs : List Entry) :
    (sortRows xs).Pairwise (fun a b => lexLe a.2 b.2 = true) :=
  List.pairwise_mergeSort (le := fun a b : Entry => lexLe a.2 b.2)
    (fun a b c h1 h2 => lexLe_trans _ _ _ h1 h2)
    (fun a b => Bool.or_eq_true_iff.mpr (lexLe_total a.2 b.2))
    xs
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
theorem Seg.word_cut (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.cut d).word src = (s.word src).take d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.cut, List.length_take, List.length_drop] at h ⊢
    rw [List.take_take]
    congr 1
    omega
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.cut, Seg.word]
theorem Seg.word_rest (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.rest d).word src = (s.word src).drop d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.rest, List.length_take, List.length_drop] at h ⊢
    rw [List.drop_take, List.drop_drop]
    all_goals (first | rfl | (congr 2; omega) | simp [Nat.add_comm])
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.rest, Seg.word]
theorem Desc.word_take (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.take src d).word src = (D.word src).take d := by
  induction D with
  | nil => intro d; simp [Desc.take, Desc.word]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.take, Desc.word]
    · by_cases hl : d < s.len src
      · have h1 : (Desc.take src d (s :: D)) = [s.cut d] := by simp [Desc.take, h0, hl]
        rw [h1]
        simp only [Desc.word, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [Seg.word_cut src s d hl]
        have : d ≤ (s.word src).length := le_of_lt hl
        rw [List.take_append_of_le_length this]
      · have h1 : (Desc.take src d (s :: D)) = s :: Desc.take src (d - s.len src) D := by
          simp [Desc.take, h0, hl]
        rw [h1]
        have h2 := ih (d - s.len src)
        simp only [Desc.word, List.flatMap_cons] at h2 ⊢
        have hle : (s.word src).length ≤ d := by
          have := hl; simp only [Seg.len] at this; omega
        rw [h2, List.take_append, List.take_of_length_le hle]
        all_goals (first | rfl | simp [Seg.len])
theorem Desc.word_drop (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.drop src d).word src = (D.word src).drop d := by
  induction D with
  | nil => intro d; simp [Desc.drop, Desc.word]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.drop]
    · by_cases hl : d < s.len src
      · have h1 : (Desc.drop src d (s :: D)) = s.rest d :: D := by simp [Desc.drop, h0, hl]
        rw [h1]
        simp only [Desc.word, List.flatMap_cons]
        rw [Seg.word_rest src s d hl, List.drop_append_of_le_length (le_of_lt hl)]
      · have h1 : (Desc.drop src d (s :: D)) = Desc.drop src (d - s.len src) D := by
          simp [Desc.drop, h0, hl]
        rw [h1, ih]
        simp only [Desc.word, List.flatMap_cons]
        have hle : (s.word src).length ≤ d := by
          have := hl; simp only [Seg.len] at this; omega
        rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
        rfl
theorem Desc.size_drop_le (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.drop src d).length ≤ D.length := by
  induction D with
  | nil => intro d; simp [Desc.drop]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.drop]
    · by_cases hl : d < s.len src
      · simp [Desc.drop, h0, hl]
      · simp only [Desc.drop, h0, hl, if_false, List.length_cons]
        have := ih (d - s.len src)
        omega
theorem Desc.size_gap (src : ℕ → List ℕ) (D : Desc) :
    ∀ d e, (D.take src d).length + (D.drop src (d+e)).length ≤ D.length + 1 := by
  induction D with
  | nil => intro d e; simp [Desc.take, Desc.drop]
  | cons s D ih =>
    intro d e
    by_cases h0 : d = 0
    · subst h0
      have := Desc.size_drop_le src (s :: D) (0+e)
      simp only [Desc.take, if_true, List.length_nil, List.length_cons] at this ⊢
      omega
    · by_cases hl : d < s.len src
      · by_cases he : d + e < s.len src
        · have h0' : d + e ≠ 0 := by omega
          simp only [Desc.take, Desc.drop, h0, hl, h0', he, if_false, if_true,
            List.length_cons, List.length_nil, List.length_singleton]
          omega
        · have h0' : d + e ≠ 0 := by omega
          have := Desc.size_drop_le src D (d + e - s.len src)
          simp only [Desc.take, Desc.drop, h0, hl, h0', he, if_false, if_true,
            List.length_cons, List.length_nil, List.length_singleton] at this ⊢
          omega
      · have h0' : d + e ≠ 0 := by omega
        have he : ¬ d + e < s.len src := by omega
        have h2 := ih (d - s.len src) e
        have h3 : d + e - s.len src = (d - s.len src) + e := by omega
        simp only [Desc.take, Desc.drop, h0, hl, h0', he, if_false, List.length_cons]
        rw [h3]
        omega
theorem Desc.size_split (src : ℕ → List ℕ) (D : Desc) (d : ℕ) :
    (D.take src d).length + (D.drop src d).length ≤ D.length + 1 := by
  simpa using Desc.size_gap src D d 0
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
theorem run_zero (P : OracleProgram) (corpus : Corpus) (x : Config w) :
    run P corpus x 0 = x := rfl
theorem run_succ_apply (P : OracleProgram) (corpus : Corpus) (x : Config w) (t : ℕ) :
    run P corpus x (t+1) = run P corpus (step P corpus x) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _
theorem run_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (m n : ℕ) :
    run P corpus x (m + n) = run P corpus (run P corpus x n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _
theorem step_word (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : Instr)
    (h : P[x.pc]? = some (.word i)) :
    step P corpus x = DynBrooks.step (P.map underlying) (fun _ => 0) x := by
  simp [step, h]
theorem toNat_ofNat_of_lt {n : ℕ} (h : n < 2^w) : (BitVec.ofNat w n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem mem_le_sum : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.sum
  | [], a, h => by simp at h
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := mem_le_sum l a h
      simp; omega
theorem wordAt_length_le {N alphabet : ℕ} {corpus : Corpus} {db : Dictionary}
    (hv : Valid N alphabet corpus db) (h : ℕ) : (wordAt corpus h).length ≤ N := by
  obtain ⟨_, hsum, _⟩ := hv
  unfold wordAt
  by_cases hh : h < corpus.size
  · have hmem : (corpus[h]?.getD []).length ∈ corpus.toList.map List.length := by
      simp only [Array.getElem?_eq_getElem hh, Option.getD_some]
      exact List.mem_map.mpr ⟨corpus[h], by simp, rfl⟩
    exact le_trans (mem_le_sum _ _ hmem) hsum
  · simp [Array.getElem?_eq_none (by omega : corpus.size ≤ h)]
theorem width_fit {d N a w : ℕ} (hd : 1 ≤ d) (hw : d * Nat.clog 2 (N+a+3) ≤ w) :
    N + a + 3 ≤ 2^w := by
  have h1 : Nat.clog 2 (N+a+3) ≤ w := le_trans (Nat.le_mul_of_pos_left _ hd) hw
  calc N + a + 3 ≤ 2 ^ Nat.clog 2 (N+a+3) := Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1
theorem assign_mem_self (x : Config w) (a : ℕ) (v : BitVec w) : (x.assign a v).mem a = v := by
  simp [DynBrooks.Config.assign]
theorem assign_mem_ne (x : Config w) (a b : ℕ) (v : BitVec w) (h : b ≠ a) :
    (x.assign a v).mem b = x.mem b := by
  simp [DynBrooks.Config.assign, Function.update, h]
theorem step_read (P : OracleProgram) (corpus : Corpus) (x : Config w) (r v : ℕ) (rest : List ℕ)
    (h : P[x.pc]? = some (.word (.read r))) (hin : x.input = v :: rest) :
    step P corpus x = { x.assign r (BitVec.ofNat w v) with input := rest } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hin]
theorem step_length (P : OracleProgram) (corpus : Corpus) (x : Config w) (d hd : ℕ)
    (h : P[x.pc]? = some (.length d hd)) :
    step P corpus x = x.assign d (BitVec.ofNat w (wordAt corpus (x.mem hd).toNat).length) := by
  simp [step, h]
theorem lcp_le_right (s t : Word) : lcp s t ≤ t.length := by
  induction s generalizing t with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases t with
    | nil => simp [lcp]
    | cons y ys =>
      have := ih ys
      rw [lcp, List.length_cons]
      split <;> omega
theorem usedCells_assign_le (x : Config w) (a : ℕ) (v : BitVec w) :
    usedCells (x.assign a v) ≤ usedCells x + 1 := by
  unfold usedCells
  have hsub : {j | (x.assign a v).mem j ≠ 0} ⊆ insert a {j | x.mem j ≠ 0} := by
    intro j hj
    by_cases hja : j = a
    · exact Or.inl hja
    · right
      simpa [DynBrooks.Config.assign, Function.update, hja] using hj
  have h1 : ({j | (x.assign a v).mem j ≠ 0} : Set ℕ).encard ≤
      (insert a {j | x.mem j ≠ 0} : Set ℕ).encard := by
    first
      | exact Set.encard_le_encard hsub
      | exact Set.encard_mono hsub
      | exact Set.encard_le_card hsub
  exact h1.trans (Set.encard_insert_le _ _)
theorem usedCells_le_of_frame {x y : Config w} {W : Set ℕ} (h : Frame x y W) :
    usedCells y ≤ usedCells x + W.encard := by
  unfold usedCells
  have hsub : {j | y.mem j ≠ 0} ⊆ {j | x.mem j ≠ 0} ∪ W := by
    intro j hj
    by_cases hjW : j ∈ W
    · exact Or.inr hjW
    · left
      have := h j hjW
      simpa [this] using hj
  have h1 : ({j | y.mem j ≠ 0} : Set ℕ).encard ≤ ({j | x.mem j ≠ 0} ∪ W : Set ℕ).encard := by
    first
      | exact Set.encard_le_encard hsub
      | exact Set.encard_mono hsub
      | exact Set.encard_le_card hsub
  exact h1.trans (Set.encard_union_le _ _)
theorem usedCells_low_slack {x z : Config w} (h : ∀ j ≥ 128, x.mem j = z.mem j) :
    usedCells x ≤ usedCells z + 128 := by
  have hf : Frame z x (Set.Iio 128) := by
    intro j hj
    exact h j (by simpa using hj)
  have := usedCells_le_of_frame hf
  have hcard : (Set.Iio 128 : Set ℕ).encard = 128 := by
    have : (Set.Iio 128 : Set ℕ) = ((Finset.range 128 : Finset ℕ) : Set ℕ) := by
      ext j; simp
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    simp
  rwa [hcard] at this
theorem leReal_of_le_nat {x : ℕ∞} {n : ℕ} {S : ℝ} (hx : x ≤ n) (hS : (n : ℝ) ≤ S) :
    LeReal x S := by
  have hne : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) hx
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨m, hm.symm, ?_⟩
  have hmn : m ≤ n := by
    rw [← hm] at hx
    exact_mod_cast hx
  exact le_trans (by exact_mod_cast hmn) hS
theorem not_completed_of_noRead {P : OracleProgram} {x : Config w} (h : NoRead P x.pc) :
    ¬ Completed P x := fun hc => by
  obtain ⟨_, r, hr⟩ := hc
  exact h r hr
theorem not_completed_of_input_ne {P : OracleProgram} {x : Config w} (h : x.input ≠ []) :
    ¬ Completed P x := fun hc => h hc.1
theorem Silent.add {P : OracleProgram} {corpus : Corpus} {x : Config w} {m n : ℕ}
    (hm : Silent P corpus x m) (hn : Silent P corpus (run P corpus x m) n) :
    Silent P corpus x (m + n) := by
  intro j hj
  by_cases hjm : j < m
  · exact hm j hjm
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
    rw [run_add]
    exact hn j' (by omega)
theorem read_state (P : OracleProgram) (corpus : Corpus) (start : Config w) (R r h : ℕ)
    (hR : P[R]? = some (.word (.read r))) (hpc : start.pc = R) (hin : start.input = [h])
    (hfit : h < 2^w) :
    (step P corpus start).pc = R + 1 ∧ (step P corpus start).input = [] ∧
    (step P corpus start).output = start.output ∧
    ((step P corpus start).mem r).toNat = h ∧
    (∀ j, j ≠ r → (step P corpus start).mem j = start.mem j) := by
  have hR' : P[start.pc]? = some (.word (.read r)) := by rw [hpc]; exact hR
  rw [step_read P corpus start r h [] hR' hin]
  refine ⟨by simp [DynBrooks.Config.assign, hpc], rfl, rfl, ?_, ?_⟩
  · simp [DynBrooks.Config.assign]
    exact toNat_ofNat_of_lt hfit
  · intro j hj
    simp [DynBrooks.Config.assign, Function.update, hj]
theorem completesAt_loop (P : OracleProgram) (corpus : Corpus) (start : Config w)
    (R r h t0 : ℕ)
    (hR : P[R]? = some (.word (.read r))) (hin : start.input = [h])
    (hsil : Silent P corpus (step P corpus start) t0)
    (hpc' : (run P corpus (step P corpus start) t0).pc = R)
    (hin' : (run P corpus (step P corpus start) t0).input = []) :
    CompletesAt P corpus start (t0 + 1) := by
  refine ⟨?_, ?_⟩
  · rw [run_succ_apply]
    exact ⟨hin', r, by rw [hpc']; exact hR⟩
  · intro j hj
    cases j with
    | zero =>
      apply not_completed_of_input_ne
      simp [run_zero, hin]
    | succ j =>
      rw [run_succ_apply]
      exact hsil j (by omega)
end Machine
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.ErrataDivergence (Word lcp)
namespace Layout
end Layout
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.MajorityReference
open DynApproxIdx.Main.ErrataDivergence (Word lcp)
theorem choose_spec {keys : List Word} {c : ℕ} (h : choose keys = some c) :
    keys.length < 2 * (child c keys).length := by
  have := List.find?_some h
  simpa using this
theorem mem_child {c : ℕ} {keys : List Word} {v : Word} (h : v ∈ child c keys) :
    (c :: v) ∈ keys := by
  unfold child at h
  rw [List.mem_filterMap] at h
  obtain ⟨w, hw, hv⟩ := h
  cases w with
  | nil => simp at hv
  | cons x xs =>
    by_cases hc : c = x
    · simp [hc] at hv
      subst hv
      subst hc
      exact hw
    · simp [hc] at hv
theorem path_prefix (f : ℕ) : ∀ (keys : List Word), keys ≠ [] →
    ∃ v ∈ keys, path f keys <+: v := by
  induction f with
  | zero =>
    intro keys hk
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil keys hk
    exact ⟨v, hv, by simp [path]⟩
  | succ f ih =>
    intro keys hk
    cases hc : choose keys with
    | none =>
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil keys hk
      exact ⟨v, hv, by simp [path, hc]⟩
    | some c =>
      have hlen := choose_spec hc
      have hne : child c keys ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen
      obtain ⟨v, hv, hpre⟩ := ih (child c keys) hne
      refine ⟨c :: v, mem_child hv, ?_⟩
      simpa [path, hc] using hpre
theorem heavy_prefix {keys : List Word} (hk : keys ≠ []) :
    ∃ v ∈ keys, heavy keys <+: v := path_prefix _ keys hk
end DynApproxIdx.Main.MajorityReference
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr feed)
open DynApproxIdx.Main.ErrataDivergence (Word lcp)
section Assembly
variable {w : ℕ}
theorem terminalTable_length (x : Config w) :
    (terminalTable x).length = (x.mem 128).toNat := by
  simp [terminalTable]
theorem layerQuery_of_body (r : Word) (P : OracleProgram) (corpus : Corpus) (db : Dictionary)
    (k : ℕ) (edit : Bool) (ready : Config w) (R rg : ℕ) (S B : ℝ)
    (hR : P[R]? = some (.word (.read rg))) (hrg : rg < 128) (hpc : ready.pc = R)
    (hfit : corpus.size < 2^w)
    (n : ℕ) (hn : usedCells ready ≤ n) (hS : (n : ℝ) + 128 ≤ S)
    (hbody : BodySpec r P corpus db k edit ready R rg S B) :
    LayerQuery r P corpus db k edit ready S B := by
  unfold LayerQuery
  intro h hh x hx hin hmem
  intro start
  have hstart_pc : start.pc = R := hx.trans hpc
  have hin_start : start.input = [h] := rfl
  have hfit_h : h < 2^w := lt_trans hh hfit
  obtain ⟨hpc1, hin1, hout1, hh1, hmem1⟩ :=
    read_state P corpus start R rg h hR hstart_pc hin_start hfit_h
  have hmem_start : ∀ j ≥ 128, start.mem j = ready.mem j := fun j hj => hmem j hj
  obtain ⟨t, ranges, hsil, ht, hlen, hused, hpcT, hinT, houtT, hmemT, hlay⟩ :=
    hbody h hh (step P corpus start) hpc1 hin1 hh1
      (fun j hj => (hmem1 j (by omega)).trans (hmem_start j hj))
  refine ⟨t + 1, ranges,
    completesAt_loop P corpus start R rg h t hR hin_start hsil hpcT hinT, ht, hlen, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero =>
      have h0 := usedCells_low_slack (x := start) (z := ready) hmem_start
      refine leReal_of_le_nat (n := n + 128) ?_ ?_
      · push_cast
        exact le_trans h0 (add_le_add_left hn _)
      · push_cast; exact hS
    | succ j =>
      rw [run_succ_apply]
      exact hused j (by omega)
  · intro y
    have hy : y = run P corpus (step P corpus start) t := run_succ_apply P corpus start t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy, hpcT, hpc]
    · rw [hy, houtT, hout1] <;> rfl
    · intro j hj; rw [hy]; exact hmemT j hj
    · exact hlay
theorem layerProgram_of_build_body (P : OracleProgram) (c A : ℝ) (e d R rg : ℕ)
    (hc : 1 ≤ c) (hA : 0 < A) (hd : 1 ≤ d)
    (hR : P[R]? = some (.word (.read rg))) (hrg : rg < 128)
    (build : ∀ (N alphabet k : ℕ) (edit : Bool) (corpus : Corpus) (db : Dictionary),
      2 ≤ N → k ≤ Nat.log 2 N → Valid N alphabet corpus db →
      ∀ w : ℕ, d * Nat.clog 2 (N+alphabet+3) ≤ w →
      let L := Real.logb 2 N
      let B := A * PairedResources.F c L k * L^e
      let S := (db.length+1 : ℕ) * B
      let init := initConfig w (buildInput N k edit db)
      ∃ t, Silent P corpus init t ∧ (run P corpus init t).pc = R ∧
        (run P corpus init t).input = [] ∧ (t : ℝ) ≤ S ∧
        (∀ j ≤ t, LeReal (usedCells (run P corpus init j)) S) ∧
        (run P corpus init t).output = [] ∧
        (∀ id ∈ terminalTable (run P corpus init t), ∃ h, (id,h) ∈ db) ∧
        (∀ id, ((terminalRanks (terminalTable (run P corpus init t)) id).length : ℝ) ≤ B) ∧
        (∃ n : ℕ, usedCells (run P corpus init t) ≤ n ∧ (n : ℝ) + 128 ≤ S) ∧
        ∃ r : Word, BodySpec r P corpus db k edit (run P corpus init t) R rg S B) :
    LayerProgram P c A e d := by
  unfold LayerProgram
  refine ⟨hc, hA, hd, ?_⟩
  intro N alphabet k edit corpus db hN hk hv w hw
  intro L B S init
  obtain ⟨t, hsil, hpc, hin, ht, hused, hout, hids, hper, ⟨n, hn, hS⟩, r, hbody⟩ :=
    build N alphabet k edit corpus db hN hk hv w hw
  have hw' := width_fit (a := alphabet) (N := N) hd hw
  have hsz : corpus.size < 2^w := by
    have := hv.1
    omega
  refine ⟨t, ⟨⟨hin, rg, by rw [hpc]; exact hR⟩, hsil⟩, ht, hused, ?_⟩
  intro ready
  exact ⟨hout, hids, hper, r,
    layerQuery_of_body r P corpus db k edit ready R rg S B hR hrg hpc hsz n hn hS hbody⟩
end Assembly
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr feed)
open PairedStaticRectangles (Interval selected select In)
section Emit
variable {w : ℕ}
theorem s4b_encode_nil : encode [] = [] := by simp [encode]
theorem s4b_encode_cons (q : Interval) (rs : List Interval) :
    encode (q :: rs) = q.1 :: q.2 :: encode rs := by simp [encode]
theorem s4b_encode_append (a b : List Interval) : encode (a ++ b) = encode a ++ encode b := by
  simp [encode]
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
theorem s4b_step_write (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : ℕ)
    (h : P[x.pc]? = some (.word (.write i))) :
    step P corpus x = { x with pc := x.pc + 1, output := x.output ++ [(x.mem i).toNat] } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]
theorem s4b_not_completed_at (P : OracleProgram) (z : Config w) (i : Instr)
    (hz : P[z.pc]? = some (.word i)) (hi : ∀ r, i ≠ .read r) : ¬ Completed P z := by
  rintro ⟨_, r, hr⟩
  rw [hz] at hr
  simp only [Option.some.injEq, Instruction.word.injEq] at hr
  exact hi r hr
theorem s4b_pow_half {w : ℕ} (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring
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
theorem read (c : Corpus) (h : P[x.pc]?=some (.word (.read d))) {rest : List ℕ}
    (hin : x.input=n::rest) (fits : n<2^w) :
    ∃ y,Span P c x y 1 ∧ Writes x y d n rest := by
  refine ⟨_,Span.one (step_read _ c x d n rest h hin) (fun a => by simpa [hin] using a.1) rfl,
     rfl,rfl,?_,fun j ne => assign_mem_ne _ _ _ _ ne⟩
  simp [assign_mem_self,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
theorem one (c : Corpus) (h : P[x.pc]?=some (.word (.one d))) (hw : 1<2^w) :
    ∃ y,Span P c x y 1 ∧ Writes x y d 1 x.input := by
  apply put (1 : BitVec w) _ (s4b_not_completed_at _ _ _ h (by simp)) (MachineLemmas.toNat_one hw)
  rw [step_word _ _ _ _ h]
  simp [DynBrooks.step,List.getElem?_map,h,underlying]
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
theorem len (c : Corpus) (h : P[x.pc]?=some (.length d i)) (key : (x.mem i).toNat=k)
    (fit : (wordAt c k).length<2^w) :
    ∃ y,Span P c x y 1 ∧ Writes x y d (wordAt c k).length x.input := by
  apply put _ (step_length P c x _ _ h)
  · rintro ⟨_,j,hj⟩;simp [h] at hj
  · simp [key,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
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

-- FetchRow
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w : ℕ} {P : OracleProgram} {c : Corpus} {x y z : Config w} {id h d : ℕ}
def fetch : OracleProgram := [.word (.read 47),.word (.read 48),.length 49 48]
def fields : List ℕ := [47,44,48,45,49,45]
def record (c : Corpus) (id h : ℕ) := [id,1,h,0,(wordAt c h).length,0]
def item := fetch ++ emit 46 44 fields
theorem fetch_run (c : Corpus) {rest : List ℕ} (code : At P x.pc fetch)
    (inp : x.input=id::h::rest) (iok : id<2^w) (hok : h<2^w) (lok : (wordAt c h).length<2^w) :
    ∃ y, Span P c x y 3 ∧ y.pc=x.pc+3 ∧ y.input=rest ∧ (y.mem 47).toNat=id ∧
      (y.mem 48).toNat=h ∧ (y.mem 49).toNat=(wordAt c h).length ∧
      ∀ j, (j<47 ∨ 49<j) → y.mem j=x.mem j := by
  obtain ⟨u,a,g⟩ := read c code.hd inp iok
  obtain ⟨v,b,f⟩ := read c (d:=48) (x:=u) (by rw [g.pc];exact code.tail.hd) g.inp hok
  obtain ⟨t,e,r⟩ := len c (d:=49) (x:=v) (by rw [f.pc,g.pc];exact code.tail.tail.hd) f.val lok
  refine ⟨t,(a.seq b).seq e,by rw [r.pc,f.pc,g.pc],r.inp.trans f.inp,?_,?_,r.val,?_⟩
  · rw [r.same _ (by decide),f.same _ (by decide),g.val]
  · rw [r.same _ (by decide),f.val]
  · intro j hj
    rw [r.same _ (by omega),f.same _ (by omega),g.same _ (by omega)]
theorem item_run (c : Corpus) {rest : List ℕ} (code : At P x.pc item)
    (inp : x.input=id::h::rest) (iok : id<2^w) (hok : h<2^w) (lok : (wordAt c h).length<2^w)
    (low : 128≤d) (lim : d+6<2^w) (ptr : (x.mem 46).toNat=d)
    (unit : (x.mem 44).toNat=1) (zero : (x.mem 45).toNat=0) :
    ∃ y, Span P c x y 15 ∧ y.pc=x.pc+15 ∧ y.input=rest ∧ (y.mem 46).toNat=d+6 ∧
      Cells y.mem d (record c id h) ∧
      ∀ j, (j<46 ∨ 49<j) → (j<d ∨ d+6≤j) → y.mem j=x.mem j := by
  obtain ⟨u,a,pc,io,v1,v2,v3,fr⟩ := fetch_run c code.left inp iok hok lok
  have hi : At P u.pc (emit 46 44 fields) := by rw [pc];exact code.right
  have one' : (u.mem 44).toNat=1 := by rw [fr _ (.inl (by decide)),unit]
  have zero' : (u.mem 45).toNat=0 := by rw [fr _ (.inl (by decide)),zero]
  have eq : fields.map (fun r => (u.mem r).toNat)=record c id h := by
    simp [fields,record,v1,v2,v3,one',zero']
  obtain ⟨t,e,g⟩ := emit_run c hi low lim (by decide) (by decide) (by decide)
    (by simp [fields]) (by rw [fr _ (.inl (by decide)),ptr]) one'
  rw [eq] at g
  refine ⟨t,a.seq e,by rw [g.pc,pc];rfl,g.inp.trans io,g.endPtr,g.data,?_⟩
  intro j adj sep
  exact (g.keep j (by omega) sep).trans (fr _ (by omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Ingest
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w : ℕ} {P : OracleProgram} {c : Corpus} {x y z : Config w} {d b exit : ℕ}
def input (db : Dictionary) := db.flatMap (fun r => [r.1,r.2])
def Fits (c : Corpus) (w : ℕ) (db : Dictionary) :=
  ∀ r ∈ db,r.1<2^w ∧ r.2<2^w ∧ (wordAt c r.2).length<2^w
def Table (c : Corpus) (m : ℕ → BitVec w) : ℕ → Dictionary → Prop
  | _,[] => True
  | d,(id,h)::xs => Cells m d (record c id h) ∧ Table c m (d+6) xs
def loop (b exit : ℕ) : OracleProgram :=
  guard 43 44 exit ++ (item ++ [.word (.jmp b)])
structure Loaded (c : Corpus) (x y : Config w) (db : Dictionary) (d exit : ℕ) : Prop where
  pc : y.pc=exit
  inp : y.input=[]
  ptr : (y.mem 46).toNat=d+6*db.length
  data : Table c y.mem d db
  keep : ∀ j, j≠43 → (j<46 ∨ 49<j) → (j<d ∨ d+6*db.length≤j) → y.mem j=x.mem j
theorem load_loop (c : Corpus) (db : Dictionary) (code : At P b (loop b exit))
    (hw : 1≤w) (max : 1<2^(w-1)) (small : db.length<2^(w-1)) (fits : Fits c w db)
    (low : 128≤d) (hi : d+6*db.length<2^w)
    (pc : x.pc=b) (io : x.input=input db) (left : (x.mem 43).toNat=db.length)
    (unit : (x.mem 44).toNat=1) (zero : (x.mem 45).toNat=0) (ptr : (x.mem 46).toNat=d) :
    ∃ y,Span P c x y (18*db.length+2) ∧ Loaded c x y db d exit := by
  induction db generalizing x d with
  | nil =>
    have hd : At P x.pc (guard 43 44 exit) := by rw [pc];exact code.left
    obtain ⟨y,e,py,iy,fy⟩ := stop c hd hw left unit max
    exact ⟨y,e,py,iy.trans io,by rw [fy _ (by decide),ptr];simp,trivial,fun j h _ _ => fy j h⟩
  | cons row db ih =>
    rcases row with ⟨id,h⟩
    rw [List.length_cons] at small hi left ⊢
    have hd : At P x.pc (guard 43 44 exit) := by rw [pc];exact code.left
    obtain ⟨u,e1,pc1,in1,count,fr⟩ := more c hd left unit small
    have body : At P (b+2) (item ++ [.word (.jmp b)]) := code.right
    have here : At P u.pc item := by rw [pc1,pc];exact body.left
    have inp : u.input=id::h::input db := in1.trans io
    obtain ⟨a,l,r⟩ := fits (id,h) (by simp)
    obtain ⟨v,e2,pc2,in2,ptr2,record',frame⟩ := item_run c here inp a l r low (by omega)
      (by rw [fr _ (by decide),ptr]) (by rw [fr _ (by decide),unit]) (by rw [fr _ (by decide),zero])
    have back : P[v.pc]?=some (.word (.jmp b)) := by rw [pc2,pc1,pc];exact body.right.hd
    let q := {v with pc:=b}
    have e3 : Span P c v q 1 := jump c back
    have keep : ∀ j,j≠43 → (j<46 ∨ 49<j) → (j<d ∨ d+6≤j) → q.mem j=x.mem j :=
      fun j hj lo sep => (frame j lo sep).trans (fr j hj)
    have next : (q.mem 43).toNat=db.length := by
      change (v.mem 43).toNat=_
      rw [frame _ (.inl (by decide)) (.inl (by omega)),count]
    obtain ⟨y,e4,g⟩ := ih (x:=q) (d:=d+6) (by omega)
      (fun j hj => fits _ (List.mem_cons_of_mem _ hj)) (by omega) (by omega) rfl in2 next
      (by rw [keep _ (by decide) (.inl (by decide)) (.inl (by omega)),unit])
      (by rw [keep _ (by decide) (.inl (by decide)) (.inl (by omega)),zero]) ptr2
    rw [show 18*(db.length+1)+2=2+15+1+(18*db.length+2) by omega]
    refine ⟨y,((e1.seq e2).seq e3).seq e4,g.pc,g.inp,?_,⟨?_,g.data⟩,?_⟩
    · rw [List.length_cons,g.ptr];omega
    · intro j hj
      have hj' : j < 6 := hj
      rw [g.keep _ (by omega) (.inr (by omega)) (.inl (by omega))]
      exact record' j hj
    · intro j ne regs sep
      rw [List.length_cons] at sep
      exact (g.keep j ne regs (by omega)).trans (keep j ne regs (by omega))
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
theorem rows_fit {db : Dictionary} (valid : Valid N a c db) (bound : N+a+3≤2^w) :
    Fits c w db := by
  intro row hr
  have m := valid.2.2.2.2.2 row hr
  have ls := wordAt_length_le valid row.2
  have cs := valid.1
  exact ⟨by omega,by omega,by omega⟩
theorem minus_one (c : Corpus) (code : P[x.pc]?=some (.word (.sub d i j)))
    (zero : (x.mem i).toNat=0) (one : (x.mem j).toNat=1) :
    ∃ y,Span P c x y 1 ∧ Writes x y d (2^w-1) x.input := by
  apply put _ (s4b_step_sub _ _ _ _ _ _ code) (s4b_not_completed_at _ _ _ code (by simp))
  rw [BitVec.toNat_sub,zero,one,Nat.add_zero,Nat.mod_eq_of_lt (by have := (x.mem j).isLt;omega)]
theorem quarter (c : Corpus) (code : P[x.pc]?=some (.word (.shr d i j)))
    (hw : 2≤w) (all : (x.mem i).toNat=2^w-1) (two : (x.mem j).toNat=2) :
    ∃ y,Span P c x y 1 ∧ Writes x y d (base w-1) x.input := by
  apply put (x.mem i >>> (x.mem j).toNat) _ (s4b_not_completed_at _ _ _ code (by simp))
  · rw [BitVec.toNat_ushiftRight,all,two,Nat.shiftRight_eq_div_pow,(quarters hw).1]
    have : 0 < base w := Nat.pow_pos (by decide)
    omega
  · rw [step_word _ _ _ _ code]
    simp [DynBrooks.step,List.getElem?_map,code,underlying]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Header
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w N k : ℕ} {P : OracleProgram} {c : Corpus} {x y : Config w}
def header : OracleProgram :=
  [.word (.read 40),
   .word (.read 41),
   .word (.read 42),
   .word (.read 43),
   .word (.one 44),
   .word (.sub 50 45 44),
   .word (.add 52 44 44),
   .word (.shr 50 50 52),
   .word (.add 46 50 44),
   .word (.add 51 43 45)]
structure Args (N k : ℕ) (edit : Bool) (db : Dictionary) (x : Config w) : Prop where
  pc : x.pc=10
  inp : x.input=input db
  Nval : (x.mem 40).toNat=N
  kval : (x.mem 41).toNat=k
  mode : (x.mem 42).toNat=if edit then 1 else 0
  left : (x.mem 43).toNat=db.length
  unit : (x.mem 44).toNat=1
  zero : (x.mem 45).toNat=0
  ptr : (x.mem 46).toNat=base w
  count : (x.mem 51).toNat=db.length
  before : (x.mem 50).toNat=base w-1
  two : (x.mem 52).toNat=2
  blank : ∀ j,128≤j → x.mem j=0
theorem header_run (c : Corpus) (edit : Bool) (db : Dictionary) (code : At P 0 header)
    (hw : 2≤w) (small : 128+N+k+db.length < 2^w) (big : 128 ≤ base w) :
    ∃ y,Span P c (initConfig w (buildInput N k edit db)) y 10 ∧ Args N k edit db y := by
  let s0 := initConfig w (buildInput N k edit db)
  have z : (s0.mem 45).toNat=0 := rfl
  have mode : (if edit then 1 else 0) < 2^w := by split <;>omega
  have quad := (quarters hw).1
  have h1 : P[s0.pc]?=some (.word (.read 40)) := by exact code.hd
  obtain ⟨s1,e1,g1⟩ := read c h1 (rfl : s0.input=N::k::(if edit then 1 else 0)::db.length::input db) (by omega)
  have h2 : P[s1.pc]?=some (.word (.read 41)) := by rw [g1.pc];exact code.tail.hd
  obtain ⟨s2,e2,g2⟩ := read c h2 g1.inp (by omega)
  have h3 : P[s2.pc]?=some (.word (.read 42)) := by rw [g2.pc, g1.pc];exact code.tail.tail.hd
  obtain ⟨s3,e3,g3⟩ := read c h3 g2.inp mode
  have h4 : P[s3.pc]?=some (.word (.read 43)) := by rw [g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.hd
  obtain ⟨s4,e4,g4⟩ := read c h4 g3.inp (by omega)
  have h5 : P[s4.pc]?=some (.word (.one 44)) := by rw [g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.hd
  obtain ⟨s5,e5,g5⟩ := one c h5 (by omega)
  have h6 : P[s5.pc]?=some (.word (.sub 50 45 44)) := by rw [g5.pc, g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.tail.hd
  obtain ⟨s6,e6,g6⟩ := minus_one c h6 (by rw [g5.same 45 (by decide), g4.same 45 (by decide), g3.same 45 (by decide), g2.same 45 (by decide), g1.same 45 (by decide), z]) (by rw [g5.val])
  have h7 : P[s6.pc]?=some (.word (.add 52 44 44)) := by rw [g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨s7,e7,g7⟩ := add c (n:=2) h7 (by rw [g6.same 44 (by decide), g5.val] <;> omega) (by omega)
  have h8 : P[s7.pc]?=some (.word (.shr 50 50 52)) := by rw [g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨s8,e8,g8⟩ := quarter c h8 hw (by rw [g7.same 50 (by decide), g6.val]) (by rw [g7.val])
  have h9 : P[s8.pc]?=some (.word (.add 46 50 44)) := by rw [g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨s9,e9,g9⟩ := add c (n:=base w) h9 (by rw [g8.val, g8.same 44 (by decide), g7.same 44 (by decide), g6.same 44 (by decide), g5.val] <;> omega) (by omega)
  have h10 : P[s9.pc]?=some (.word (.add 51 43 45)) := by rw [g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨s10,e10,g10⟩ := add c (n:=db.length) h10 (by rw [g9.same 43 (by decide), g8.same 43 (by decide), g7.same 43 (by decide), g6.same 43 (by decide), g5.same 43 (by decide), g4.val, g9.same 45 (by decide), g8.same 45 (by decide), g7.same 45 (by decide), g6.same 45 (by decide), g5.same 45 (by decide), g4.same 45 (by decide), g3.same 45 (by decide), g2.same 45 (by decide), g1.same 45 (by decide), z] <;> omega) (by omega)
  refine ⟨s10,(((((((((e1.seq e2).seq e3).seq e4).seq e5).seq e6).seq e7).seq e8).seq e9).seq e10),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    rfl
  · rw [g10.inp, g9.inp, g8.inp, g7.inp, g6.inp, g5.inp, g4.inp];rfl
  · rw [g10.same 40 (by decide), g9.same 40 (by decide), g8.same 40 (by decide), g7.same 40 (by decide), g6.same 40 (by decide), g5.same 40 (by decide), g4.same 40 (by decide), g3.same 40 (by decide), g2.same 40 (by decide), g1.val]
  · rw [g10.same 41 (by decide), g9.same 41 (by decide), g8.same 41 (by decide), g7.same 41 (by decide), g6.same 41 (by decide), g5.same 41 (by decide), g4.same 41 (by decide), g3.same 41 (by decide), g2.val]
  · rw [g10.same 42 (by decide), g9.same 42 (by decide), g8.same 42 (by decide), g7.same 42 (by decide), g6.same 42 (by decide), g5.same 42 (by decide), g4.same 42 (by decide), g3.val]
  · rw [g10.same 43 (by decide), g9.same 43 (by decide), g8.same 43 (by decide), g7.same 43 (by decide), g6.same 43 (by decide), g5.same 43 (by decide), g4.val]
  · rw [g10.same 44 (by decide), g9.same 44 (by decide), g8.same 44 (by decide), g7.same 44 (by decide), g6.same 44 (by decide), g5.val]
  · rw [g10.same 45 (by decide), g9.same 45 (by decide), g8.same 45 (by decide), g7.same 45 (by decide), g6.same 45 (by decide), g5.same 45 (by decide), g4.same 45 (by decide), g3.same 45 (by decide), g2.same 45 (by decide), g1.same 45 (by decide), z]
  · rw [g10.same 46 (by decide), g9.val]
  · rw [g10.val]
  · rw [g10.same 50 (by decide), g9.same 50 (by decide), g8.val]
  · rw [g10.same 52 (by decide), g9.same 52 (by decide), g8.same 52 (by decide), g7.val]
  · intro j hj
    rw [g10.same j (by omega), g9.same j (by omega), g8.same j (by omega), g7.same j (by omega), g6.same j (by omega), g5.same j (by omega), g4.same j (by omega), g3.same j (by omega), g2.same j (by omega), g1.same j (by omega)]
    rfl
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Initial
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config Instr)
open Native
variable {w N a k exit : ℕ} {P : OracleProgram} {c : Corpus} {db : Dictionary} {edit : Bool}
def initial (exit : ℕ) := header ++ loop 10 exit
structure Initial (N k : ℕ) (edit : Bool) (c : Corpus) (db : Dictionary) (exit : ℕ) (x : Config w) : Prop where
  pc : x.pc=exit
  inp : x.input=[]
  out : x.output=[]
  Nval : (x.mem 40).toNat=N
  kval : (x.mem 41).toNat=k
  mode : (x.mem 42).toNat=if edit then 1 else 0
  unit : (x.mem 44).toNat=1
  zero : (x.mem 45).toNat=0
  stop : (x.mem 46).toNat=base w+6*db.length
  count : (x.mem 51).toNat=db.length
  before : (x.mem 50).toNat=base w-1
  two : (x.mem 52).toNat=2
  room : base w+6*db.length<2^(w-1)
  rows : Table c x.mem (base w) db
  blank : ∀ j,128≤j → (j<base w ∨ base w+6*db.length≤j) → x.mem j=0
theorem initial_run (code : At P 0 (initial exit)) (hN : 2≤N) (hk : k≤Nat.log 2 N)
    (valid : Valid N a c db) (wide : 5*Nat.clog 2 (N+a+3) ≤ w) (edit : Bool) :
    ∃ y, Span P c (initConfig w (buildInput N k edit db)) y (18*db.length+12) ∧
      Initial N k edit c db exit y := by
  obtain ⟨hw,cap⟩ := fit hN wide
  obtain ⟨full,half⟩ := quarters hw
  have kn := hk.trans (Nat.log_le_self _ _)
  have sz := valid.2.2.2.1
  obtain ⟨x,e1,g⟩ := header_run (N:=N) (k:=k) c edit db code.left hw (by omega) (by omega)
  obtain ⟨y,e2,v⟩ := load_loop c db (b:=10) (exit:=exit) code.right (by omega) (by omega)
    (by omega) (rows_fit valid (by omega)) (by omega : 128 ≤ base w) (by omega)
    g.pc g.inp g.left g.unit g.zero g.ptr
  have keep (j : ℕ) (ne : j≠43) (r : j<46 ∨ 49<j) (small : j<128) : y.mem j=x.mem j :=
    v.keep j ne r (.inl (by omega))
  rw [show 18*db.length+12=10+(18*db.length+2) by omega]
  refine ⟨y,e1.seq e2,v.pc,v.inp,e2.out.trans e1.out,?_,?_,?_,?_,?_,v.ptr,?_,?_,?_,by omega,v.data,?_⟩
  · rw [keep _ (by decide) (by decide) (by decide),g.Nval]
  · rw [keep _ (by decide) (by decide) (by decide),g.kval]
  · rw [keep _ (by decide) (by decide) (by decide),g.mode]
  · rw [keep _ (by decide) (by decide) (by decide),g.unit]
  · rw [keep _ (by decide) (by decide) (by decide),g.zero]
  · rw [keep _ (by decide) (by decide) (by decide),g.count]
  · rw [keep _ (by decide) (by decide) (by decide),g.before]
  · rw [keep _ (by decide) (by decide) (by decide),g.two]
  · intro j lo sep
    exact (v.keep j (by omega) (.inr (by omega)) sep).trans (g.blank j lo)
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
def copyID : OracleProgram := [.word (.load 56 53),.word (.sub 56 56 44),
  .word (.load 57 56),.word (.add 53 53 44)] ++ emit 54 44 [57]
structure Copied (x y : Config w) (s d id : ℕ) : Prop where
  pc : y.pc=x.pc+6
  inp : y.input=x.input
  src : (y.mem 53).toNat=s+1
  dest : (y.mem 54).toNat=d+1
  data : (y.mem d).toNat=id
  keep : ∀ j,(j<53 ∨ j=55 ∨ 57<j) → j≠d → y.mem j=x.mem j
theorem copyID_run (c : Corpus) (code : At P x.pc copyID)
    (dest : (x.mem 54).toNat=d) (src : (x.mem 53).toNat=s) (unit : (x.mem 44).toNat=1)
    (ptr : (x.mem s).toNat=p+1) (value : (x.mem p).toNat=id)
    (low : 128≤d) (hi : d+1<2^w) (size : s+1<2^w) (start : 128≤p) :
    ∃ y,Span P c x y 6 ∧ Copied x y s d id := by
  obtain ⟨u,e1,g1⟩ := load c code.left.hd src ptr
  have h2 : P[u.pc]?=some (.word (.sub 56 56 44)) := by rw [g1.pc];exact code.left.tail.hd
  obtain ⟨v,e2,g2⟩ := sub c (n:=p) h2 (by rw [g1.val,g1.same _ (by decide),unit];omega)
  have h3 : P[v.pc]?=some (.word (.load 57 56)) := by rw [g2.pc,g1.pc];exact code.left.tail.tail.hd
  obtain ⟨t,e3,g3⟩ := load c (n:=id) h3 g2.val (by rw [g2.same _ (by omega),g1.same _ (by omega),value])
  have h4 : P[t.pc]?=some (.word (.add 53 53 44)) := by
    rw [g3.pc,g2.pc,g1.pc];exact code.left.tail.tail.tail.hd
  have f (j : ℕ) (a : j≠56) (b : j≠57) : t.mem j=x.mem j := by
    rw [g3.same _ b,g2.same _ a,g1.same _ a]
  obtain ⟨z,e4,g4⟩ := add c (n:=s+1) h4 (by
    rw [f _ (by decide) (by decide),f _ (by decide) (by decide),src,unit]) size
  have body : At P z.pc (emit 54 44 [57]) := by rw [g4.pc,g3.pc,g2.pc,g1.pc];exact code.right
  obtain ⟨y,e5,g⟩ := emit_run c body low hi (by decide) (by decide) (by decide) (by simp)
    (by rw [g4.same _ (by decide),f _ (by decide) (by decide),dest])
    (by rw [g4.same _ (by decide),f _ (by decide) (by decide),unit])
  have val : (y.mem d).toNat=(z.mem 57).toNat := g.data 0 (by simp)
  refine ⟨y,(((e1.seq e2).seq e3).seq e4).seq e5,?_,?_,?_,g.endPtr,?_,?_⟩
  · rw [g.pc,g4.pc,g3.pc,g2.pc,g1.pc];rfl
  · rw [g.inp,g4.inp,g3.inp,g2.inp,g1.inp]
  · rw [g.keep _ (by decide) (.inl (by omega)),g4.val]
  · rw [val,g4.same _ (by decide),g3.val]
  · intro j a b
    rw [g.keep _ (by omega) (by simp;omega),g4.same _ (by omega),f _ (by omega) (by omega)]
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
theorem terminalRows_le (db : List Entry) : (terminalRows db).length ≤ db.length := by
  let r := heavy (db.map Prod.snd)
  let f := fun e : Entry => lcp r e.2
  have h := (bucket_partition_local f db r.length).2.1
  rw [(exact_bin f db r.length).2] at h
  unfold terminalRows dropRows
  rw [List.length_map]
  exact h.length_eq.trans_le (List.length_filter_le _ _)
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
theorem cut_right (db : List Entry) (p : Word) : cut db p ≤ p.length :=
  Native.lcp_le_right _ _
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
theorem nonterminal_half (db : List Entry) (p : Word) (h : cut db p < (ref db).length) :
    2 * (eqRows db p).length ≤ db.length := by
  have hperm : (eqRows db p).Perm (db.filter fun e => off db e = cut db p) :=
    (bucket_partition_local (off db) db (cut db p)).2.1
  rw [hperm.length_eq]
  have hw := path_bin_strict (height (db.map Prod.snd)) (db.map Prod.snd) (cut db p) h
  rw [List.filter_map,List.length_map,List.length_map] at hw
  exact hw.le
theorem tie_half (edit : Bool) (db : List Entry) (p : Word) :
    2 * (tie edit db p).next.2.length ≤ db.length := by
  unfold tie
  cases h : p.drop (cut db p) with
  | nil => simp
  | cons x xs =>
    by_cases ht : cut db p = (ref db).length
    · simp only [if_pos ht]
      exact (dispatch_half edit db x xs).trans (terminalRows_le db)
    · simp only [if_neg ht,dropRows,List.length_map]
      exact nonterminal_half db p (lt_of_le_of_ne (cut_left db p) ht)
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
theorem side_length (edit : Bool) (x : ℕ) (p : Word) (bs : List Bucket) (ts : List Piece) :
    (side edit x p bs ts).length ≤ 3 * ts.length := by
  unfold side
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have h : (misses edit x p (pieceRows bs t)).length ≤ 3 := by cases edit <;> simp [misses]
    omega
theorem tie_length (edit : Bool) (db : List Entry) (p : Word) :
    (tie edit db p).kids.length ≤ 6 * (tie edit db p).steps := by
  unfold tie
  cases p.drop (cut db p) with
  | nil => simp
  | cons x xs =>
    by_cases h : cut db p = (ref db).length
    · let bs := bins tag (terminalRows db)
      let g := ErrataBuckets.splitAt bs (x+1)
      simp only [if_pos h]
      change (side edit x xs bs g.lower ++ side edit x xs bs g.upper).length ≤ 6*g.steps
      rw [List.length_append]
      have hl := side_length edit x xs bs g.lower
      have hu := side_length edit x xs bs g.upper
      have hh : g.lower.length + g.upper.length ≤ 2*g.steps := pieces_bound (x+1) _
      omega
    · simp [h]
theorem lower_length (edit : Bool) (db : List Entry) (p : Word) :
    (lower edit db p).length ≤ 6 * steps edit db p := by
  let g := outer db p
  have hh : g.lower.length + g.upper.length ≤ 2*g.steps := pieces_bound (cut db p) _
  have hf : (outside edit db p).length ≤ 3 * (g.lower.length + g.upper.length) :=
    (fanout edit (ref db) p (groups db) g).trans (Nat.mul_le_mul_right _ (by split <;> decide))
  have ht := tie_length edit db p
  unfold lower steps
  rw [List.length_append]
  change _ ≤ 6 * (g.steps + _)
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
end

-- HourSeek
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
theorem Stable.refl (x : Config w) : Stable x x := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Stable.trans {x y z : Config w} (h : Stable x y) (g : Stable y z) : Stable x z :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun j hj => (g.2.2 j hj).trans (h.2.2 j hj)⟩
theorem Stable.upd (x : Config w) (d : ℕ) (v : BitVec w) (h : ¬protectedCell d) :
    Stable x (x.assign d v) :=
  ⟨rfl,rfl,fun j hj => assign_mem_ne x d j v (by intro e;subst j;contradiction)⟩
theorem Stable.heap {x y : Config w} (h : Stable x y) {j : ℕ} (hj : 128 ≤ j) :
    y.mem j = x.mem j := h.2.2 j (by unfold protectedCell;omega)
variable {P : OracleProgram} {corpus : Corpus} {x y : Config w} {budget : ℕ} {post : Config w → Prop}
theorem stop (h : post x) : Reaches P corpus x budget post := by
  refine ⟨0,Nat.zero_le _,fun _ hj => by omega,?_,h⟩
  intro j hj
  have : j = 0 := by omega
  subst j;exact Stable.refl x
theorem Moves.push (h : Moves P corpus x y) (g : Reaches P corpus y budget post) :
    Reaches P corpus x (budget+1) post := by
  obtain ⟨t,ht,hs,ha,hp⟩ := g
  refine ⟨t+1,Nat.succ_le_succ ht,?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact h.2.1
    | succ j =>
      rw [run_succ_apply,h.1]
      exact hs j (by omega)
  · intro j hj
    cases j with
    | zero => exact Stable.refl x
    | succ j =>
      rw [run_succ_apply,h.1]
      exact h.2.2.trans (ha j (by omega))
  · rw [run_succ_apply,h.1];exact hp
theorem Reaches.mono {n : ℕ} (h : Reaches P corpus x n post) (h' : n ≤ budget) :
    Reaches P corpus x budget post := by
  obtain ⟨t,ht,rest⟩ := h
  exact ⟨t,ht.trans h',rest⟩
theorem loadMove (corpus : Corpus) {d i : ℕ}
    (h : P[x.pc]? = some (.word (.load d i))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem (x.mem i).toNat)) :=
  ⟨s4b_step_load P corpus x d i h,s4b_not_completed_at P x _ h (by simp), Stable.upd _ _ _ hd⟩
theorem addMove (corpus : Corpus) {d i j : ℕ}
    (h : P[x.pc]? = some (.word (.add d i j))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem i + x.mem j)) :=
  ⟨s4b_step_add P corpus x d i j h,s4b_not_completed_at P x _ h (by simp), Stable.upd _ _ _ hd⟩
theorem subMove (corpus : Corpus) {d i j : ℕ}
    (h : P[x.pc]? = some (.word (.sub d i j))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem i - x.mem j)) :=
  ⟨s4b_step_sub P corpus x d i j h,s4b_not_completed_at P x _ h (by simp), Stable.upd _ _ _ hd⟩
theorem jumpMove (corpus : Corpus) {l : ℕ} (h : P[x.pc]? = some (.word (.jmp l))) :
    Moves P corpus x {x with pc := l} :=
  ⟨s4b_step_jmp P corpus x l h,s4b_not_completed_at P x _ h (by simp),Stable.refl _⟩
theorem takeMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = true) :
    Moves P corpus x {x with pc := l} :=
  ⟨s4b_step_bltz_taken P corpus x _ _ h hm,s4b_not_completed_at P x _ h (by simp),Stable.refl _⟩
theorem fallMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = false) :
    Moves P corpus x {x with pc := x.pc + 1} :=
  ⟨s4b_step_bltz_fall P corpus x _ _ h hm,s4b_not_completed_at P x _ h (by simp),Stable.refl _⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
theorem Ready.after {m : ℕ → BitVec w} {q : ℕ} {x y : Config w} (r : Ready m q x)
    (h : Stable x y) : Ready m q y := by
  refine ⟨by rw [h.2.2 2 (by simp [protectedCell]),r.1],?_,?_⟩
  · intro d hd hd'
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl <;>
      rw [h.2.2 _ (by simp [protectedCell])] <;> exact r.2.1 _ hd hd'
  · intro j hj
    rw [h.heap hj,r.2.2 j hj]
variable {P : OracleProgram} {b exit : ℕ} {x : Config w}
variable {m : ℕ → BitVec w} {q p : ℕ}
theorem ptr_addr (r : Ready m q x) (hp : (x.mem 1).toNat = p) (hh : p+4 < 2^w)
    (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 4) :
    (x.mem 1 + x.mem (4+d)).toNat = p+d := by
  rw [MachineLemmas.toNat_add_of_lt _ _ (by rw [hp,r.2.1 d h1 h2];omega),hp,r.2.1 d h1 h2]
theorem read_field (corpus : Corpus) (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w)
    (d z : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 4) (hz : ¬protectedCell z)
    (ha : P[x.pc]? = some (.word (.add 4 1 (4+d))))
    (hl : P[x.pc+1]? = some (.word (.load z 4))) :
    ∃ y t, Moves P corpus x y ∧ Moves P corpus y t ∧
      t.pc = x.pc + 2 ∧ t.mem z = m (p+d) ∧
      (∀ j, j ≠ 4 → j ≠ z → t.mem j = x.mem j) := by
  let y := x.assign 4 (x.mem 1 + x.mem (4+d))
  have hya : Moves P corpus x y := addMove corpus ha (by simp [protectedCell])
  have hy : (y.mem 4).toNat = p+d := by
    rw [show y.mem 4 = _ from assign_mem_self x 4 _,ptr_addr r hp hh d h1 h2]
  have hl' : P[y.pc]? = some (.word (.load z 4)) := hl
  let t := y.assign z (y.mem (y.mem 4).toNat)
  have hyt : Moves P corpus y t := loadMove corpus hl' hz
  refine ⟨y,t,hya,hyt,rfl,?_,?_⟩
  · rw [show t.mem z = _ from assign_mem_self y z _,hy,(r.after hya.2.2).2.2 _ (by omega)]
  · intro j h4 hj
    rw [show t.mem j = y.mem j from assign_mem_ne y z j _ hj]
    exact assign_mem_ne x 4 j _ h4
theorem finish (corpus : Corpus) (hP : s4b_AtO P b (loop b exit)) (hpc : x.pc = b+6)
    (r : Ready m q x) (hp : (x.mem 1).toNat = p) (h0 : 128 ≤ p) (hh : p+4 < 2^w) :
    Reaches P corpus x 5 (Goal exit (m (p+1)).toNat (m (p+2)).toNat) := by
  obtain ⟨y,t,h1,h2,ht,hv,hm⟩ := read_field (P := P) corpus r hp h0 hh 1 9
    (by decide) (by decide) (by simp [protectedCell])
    (by rw [hpc];exact hP 6 (by simp [loop])) (by rw [hpc];exact hP 7 (by simp [loop]))
  have hr := (r.after h1.2.2).after h2.2.2
  have hpt : (t.mem 1).toNat = p := by rw [hm 1 (by decide) (by decide),hp]
  obtain ⟨u,v,h3,h4,hpcv,hv',hm'⟩ := read_field (P := P) corpus hr hpt h0 hh 2 10
    (by decide) (by decide) (by simp [protectedCell])
    (by rw [ht,hpc];exact hP 8 (by simp [loop])) (by rw [ht,hpc];exact hP 9 (by simp [loop]))
  have hj : P[v.pc]? = some (.word (.jmp exit)) := by
    rw [hpcv,ht,hpc]; exact hP 10 (by simp [loop])
  apply h1.push
  apply h2.push
  apply h3.push
  apply h4.push
  apply (jumpMove (x := v) corpus hj).push
  apply stop
  change exit = exit ∧ (v.mem 9).toNat = _ ∧ (v.mem 10).toNat = _
  rw [hm' 9 (by decide) (by decide),hv,hv']
  exact ⟨rfl,rfl,rfl⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
theorem descend (corpus : Corpus) (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w)
    (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 4)
    (ha : P[x.pc]? = some (.word (.add 4 1 (4+d))))
    (hl : P[x.pc+1]? = some (.word (.load 1 4)))
    (hj : P[x.pc+2]? = some (.word (.jmp b)))
    (next : ContinueAt P corpus b q (m (p+d)).toNat m n post) :
    Reaches P corpus x (n+3) post := by
  obtain ⟨y,t,ha',hl',ht,hv,_⟩ :=
    read_field (P := P) corpus r hp h0 hh d 1 h1 h2 (by simp [protectedCell]) ha hl
  have hj' := jumpMove (x := t) (P := P) (l := b) corpus (by rw [ht]; exact hj)
  apply ha'.push
  apply hl'.push
  apply hj'.push
  apply next _ rfl (((r.after ha'.2.2).after hl'.2.2).after hj'.2.2)
  exact congrArg BitVec.toNat hv
theorem go_left (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w) (hpc : x.pc = b+11)
    (next : ContinueAt P corpus b q (m (p+3)).toNat m n post) :
    Reaches P corpus x (n+3) post :=
  descend corpus r hp h0 hh 3 (by decide) (by decide)
    (by rw [hpc];exact hP 11 (by simp [loop]))
    (by rw [hpc];exact hP 12 (by simp [loop]))
    (by rw [hpc];exact hP 13 (by simp [loop])) next
theorem go_right (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w) (hpc : x.pc = b+14)
    (next : ContinueAt P corpus b q (m (p+4)).toNat m n post) :
    Reaches P corpus x (n+3) post :=
  descend corpus r hp h0 hh 4 (by decide) (by decide)
    (by rw [hpc];exact hP 14 (by simp [loop]))
    (by rw [hpc];exact hP 15 (by simp [loop]))
    (by rw [hpc];exact hP 16 (by simp [loop])) next
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
theorem compare_keys (corpus : Corpus) (hw : 1 ≤ w) (r : Ready m q x)
    (hp : (x.mem 1).toNat = p) (i j l : ℕ)
    (ha : P[x.pc]? = some (.word (.sub 4 i j)))
    (hb : P[x.pc+1]? = some (.word (.bltz 4 l)))
    (hi : (x.mem i).toNat < 2^(w-1)) (hj : (x.mem j).toNat < 2^(w-1))
    (hit : (x.mem i).toNat < (x.mem j).toNat →
      ∀ z : Config w, z.pc = l → Ready m q z → (z.mem 1).toNat = p →
        z.mem 3 = x.mem 3 → Reaches P corpus z n post)
    (miss : (x.mem j).toNat ≤ (x.mem i).toNat →
      ∀ z : Config w, z.pc = x.pc+2 → Ready m q z → (z.mem 1).toNat = p →
        z.mem 3 = x.mem 3 → Reaches P corpus z n post) :
    Reaches P corpus x (n+2) post := by
  let y := x.assign 4 (x.mem i - x.mem j)
  have hy : Moves P corpus x y := subMove corpus ha (by simp [protectedCell])
  have ha' : P[y.pc]? = some (.word (.bltz 4 l)) := hb
  have h1 : (y.mem 1).toNat = p := by rw [show y.mem 1 = x.mem 1 from assign_mem_ne x 4 1 _ (by decide),hp]
  have h3 : y.mem 3 = x.mem 3 := assign_mem_ne x 4 3 _ (by decide)
  have h4 : y.mem 4 = x.mem i - x.mem j := assign_mem_self x 4 _
  apply hy.push
  rcases lt_or_ge (x.mem i).toNat (x.mem j).toNat with h|h
  · have hy' := takeMove (x := y) corpus ha' (by rw [h4]; exact s4b_msb_sub_lt _ _ hw h hj)
    apply hy'.push
    exact hit h _ rfl ((r.after hy.2.2).after hy'.2.2) h1 h3
  · have hy' := fallMove (x := y) corpus ha' (by rw [h4]; exact s4b_msb_sub_ge _ _ h hi)
    apply hy'.push
    exact miss h _ rfl ((r.after hy.2.2).after hy'.2.2) h1 h3
theorem fetch_key (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (hpc : x.pc = b) (r : Ready m q x) (hp : (x.mem 1).toNat = p) (h0 : 128 ≤ p)
    (hit : (m p).msb = true →
      ∀ z : Config w, z.pc = b+6 → Ready m q z → (z.mem 1).toNat = p →
        Reaches P corpus z n post)
    (miss : (m p).msb = false →
      ∀ z : Config w, z.pc = b+2 → Ready m q z → (z.mem 1).toNat = p →
        z.mem 3 = m p → Reaches P corpus z n post) :
    Reaches P corpus x (n+2) post := by
  let y := x.assign 3 (x.mem (x.mem 1).toNat)
  have h1 : P[x.pc]? = some (.word (.load 3 1)) := by rw [hpc];exact hP 0 (by simp [loop])
  have hy : Moves P corpus x y := loadMove corpus h1 (by simp [protectedCell])
  have h2 : P[y.pc]? = some (.word (.bltz 3 (b+6))) := by
    rw [show y.pc = x.pc+1 from rfl,hpc];exact hP 1 (by simp [loop])
  have hp' : (y.mem 1).toNat = p :=
    (congrArg BitVec.toNat (assign_mem_ne x 3 1 _ (by decide))).trans hp
  have h3 : y.mem 3 = m p := by
    rw [show y.mem 3 = _ from assign_mem_self x 3 _,hp,r.2.2 p h0]
  apply hy.push
  cases e : (m p).msb with
  | true =>
    have ht := takeMove (x := y) corpus h2 (by rw [h3,e])
    apply ht.push
    exact hit e _ rfl ((r.after hy.2.2).after ht.2.2) hp'
  | false =>
    have hf := fallMove (x := y) corpus h2 (by rw [h3,e])
    apply hf.push
    exact miss e _ (by change x.pc + 2 = _;rw [hpc]) ((r.after hy.2.2).after hf.2.2) hp' h3
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
theorem empty_record (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (h0 : 128 ≤ p) (hh : p+4 < 2^w) (he : (m p).msb = true) :
    ContinueAt P corpus b q p m 7 (Goal exit (m (p+1)).toNat (m (p+2)).toNat) := by
  intro z pc r hp
  apply fetch_key corpus hP pc r hp h0
  · intro _ y pc' r' hp'
    exact finish corpus hP pc' r' hp' h0 hh
  · intro h
    rw [he] at h
    contradiction
theorem node_step (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (hw : 1 ≤ w) (hq : q < 2^(w-1)) (h0 : 128 ≤ p) (hh : p+4 < 2^w)
    (hk : (m p).toNat < 2^(w-1)) (hn : 2 ≤ n)
    (hl : q < (m p).toNat → ContinueAt P corpus b q (m (p+3)).toNat m n post)
    (hr : (m p).toNat < q → ContinueAt P corpus b q (m (p+4)).toNat m n post)
    (he : q = (m p).toNat → post = Goal exit (m (p+1)).toNat (m (p+2)).toNat) :
    ContinueAt P corpus b q p m (n+9) post := by
  intro z pc r hp
  apply fetch_key corpus hP pc r hp h0
  · intro h
    rw [MachineLemmas.msb_false_of_lt _ hk] at h
    contradiction
  intro _ y py ry hy ky
  apply compare_keys corpus hw ry hy 2 3 (b+11)
    (by rw [py];exact hP 2 (by simp [loop])) (by rw [py];exact hP 3 (by simp [loop]))
    (by rw [ry.1];exact hq) (by rw [ky];exact hk)
  · intro h u pu ru hu _
    rw [ry.1,ky] at h
    exact (go_left corpus hP ru hu h0 hh pu (hl h)).mono (by omega)
  intro h u pu ru hu ku
  rw [ry.1,ky] at h
  rw [py] at pu
  rw [ky] at ku
  apply compare_keys corpus hw ru hu 3 2 (b+14)
    (by rw [pu];exact hP 4 (by simp [loop])) (by rw [pu];exact hP 5 (by simp [loop]))
    (by rw [ku];exact hk) (by rw [ru.1];exact hq)
  · intro h' v pv rv hv _
    rw [ru.1,ku] at h'
    exact go_right corpus hP rv hv h0 hh pv (hr h')
  intro h' v pv rv hv _
  rw [ru.1,ku] at h'
  rw [pu] at pv
  rw [he (by omega)]
  exact (finish corpus hP pv rv hv h0 hh).mono (by omega)
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
end

-- HourCompose
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
theorem Tape.split {xs ys : List ℕ} (h : Tape m p (xs++ys)) :
    Tape m p xs ∧ Tape m (p+xs.length) ys := by
  constructor
  · intro i hi
    exact (h i (by simp;omega)).trans (List.getElem_append_left hi)
  · intro i hi
    have hm := h (xs.length+i) (by simp;omega)
    rw [List.getElem_append_right (by omega),← Nat.add_assoc] at hm
    simpa only [Nat.add_sub_cancel_left] using hm
theorem key_msb (_hw : 1 ≤ w) (v : BitVec w) (hv : v.toNat = 2^(w-1)) : v.msb = true := by
  rw [BitVec.msb_eq_decide,hv]
  simp
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
open WeightedGroups
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
open WeightedGroups
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {corpus : Corpus} {K T : ℕ → Prop} {x y z : Config w}
variable {n l : ℕ} {a c : List ℕ}
theorem Sends.last (h : Sends P corpus K x y n a) :
    y.input = x.input ∧ ∀ i, K i → y.mem i = x.mem i := by
  obtain ⟨t,_,rfl,_,hh,_⟩ := h
  exact hh _ le_rfl
theorem Sends.chain (h : Sends P corpus K x y n a) (g : Sends P corpus K y z l c) :
    Sends P corpus K x z (n+l) (a++c) := by
  have h0 := h.last
  obtain ⟨u,hu,rfl,hs,hf,ho⟩ := h
  obtain ⟨v,hv,rfl,gs,gf,go⟩ := g
  refine ⟨u+v,Nat.add_le_add hu hv,?_,hs.add gs,?_,?_⟩
  · rw [Nat.add_comm,run_add]
  · intro j hj
    by_cases hj' : j ≤ u
    · exact hf j hj'
    obtain ⟨i,rfl⟩ : ∃ i, j = i+u := ⟨j-u,by omega⟩
    rw [run_add]
    have hi := gf i (by omega)
    exact ⟨hi.1.trans h0.1,fun k hk => (hi.2 k hk).trans (h0.2 k hk)⟩
  · rw [go,ho,List.append_assoc]
theorem Sends.weaken (h : Sends P corpus K x y n a) (ht : ∀ i, T i → K i) (hn : n ≤ l) :
    Sends P corpus T x y l a := by
  obtain ⟨u,hu,hr,hs,hf,ho⟩ := h
  exact ⟨u,hu.trans hn,hr,hs,fun j hj =>
    ⟨(hf j hj).1,fun i hi => (hf j hj).2 i (ht i hi)⟩,ho⟩
theorem Moves.sends (h : Moves P corpus x y) (hk : ∀ i, K i → y.mem i = x.mem i) :
    Sends P corpus K x y 1 [] := by
  refine ⟨1,le_rfl,h.1,fun j hj => ?_,?_,by rw [h.2.2.2.1,List.append_nil]⟩
  · have : j = 0 := by omega
    subst j;exact h.2.1
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    · rw [show run P corpus x 1 = y from h.1]
      exact ⟨h.2.2.1,hk⟩
theorem Reaches.sends {post : Config w → Prop} (h : Reaches P corpus x n post) :
    ∃ y, Sends P corpus protectedCell x y n [] ∧ post y := by
  obtain ⟨t,ht,hs,hf,ho⟩ := h
  exact ⟨_,⟨t,ht,rfl,hs,fun j hj => ⟨(hf j hj).1,(hf j hj).2.2⟩,
    by rw [List.append_nil];exact (hf _ le_rfl).2.1⟩,ho⟩
theorem send_word (corpus : Corpus) (K : ℕ → Prop) {i : ℕ}
    (h : P[x.pc]? = some (.word (.write i))) :
    Sends P corpus K x {x with pc := x.pc+1, output := x.output ++ [(x.mem i).toNat]}
      1 [(x.mem i).toNat] := by
  have hs := s4b_step_write P corpus x i h
  refine ⟨1,le_rfl,hs,?_,?_,rfl⟩
  · intro j hj
    have : j = 0 := by omega
    subst j;exact s4b_not_completed_at P x _ h (by simp)
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    · rw [show run P corpus x 1 = step P corpus x from rfl,hs]
      exact ⟨rfl,fun _ _ => rfl⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {corpus : Corpus} {x y : Config w}
variable {b exit lo hi : ℕ}
theorem sub_pair (corpus : Corpus) (h : P[x.pc]? = some (.word (.sub 4 lo hi))) :
    ∃ y, Sends P corpus keepPair x y 1 [] ∧ y.pc = x.pc+1 ∧ y.mem 4 = x.mem lo - x.mem hi := by
  have hm := subMove (x := x) corpus h (by simp [protectedCell])
  exact ⟨_,hm.sends (fun i hi => assign_mem_ne x 4 i _ hi),rfl,assign_mem_self _ _ _⟩
theorem jump_pair (corpus : Corpus) (h : P[x.pc]? = some (.word (.jmp exit))) :
    Sends P corpus keepPair x {x with pc := exit} 1 [] :=
  (jumpMove (x := x) corpus h).sends (fun _ _ => rfl)
theorem pair_body (corpus : Corpus) (hP : s4b_AtO P b (pairCode b exit lo hi))
    (pc : x.pc = b+3) (hlo : lo ≠ 4) (hone : (x.mem 5).toNat = 1)
    (h : (x.mem lo).toNat < (x.mem hi).toNat) :
    ∃ y, Sends P corpus keepPair x y 4 [(x.mem lo).toNat,(x.mem hi).toNat - 1] ∧ y.pc = exit := by
  have h3 : P[x.pc]? = some (.word (.sub 4 hi 5)) := by rw [pc];exact hP 3 (by simp [pairCode])
  obtain ⟨u,hu,pu,mu⟩ := sub_pair (x := x) corpus h3
  have hv : P[u.pc]? = some (.word (.write lo)) := by rw [pu,pc];exact hP 4 (by simp [pairCode])
  have hv' := send_word (x := u) corpus keepPair hv
  have ht : P[u.pc+1]? = some (.word (.write 4)) := by rw [pu,pc];exact hP 5 (by simp [pairCode])
  let v := {u with pc := u.pc+1,output := u.output ++ [(u.mem lo).toNat]}
  have ht' := send_word (x := v) corpus keepPair ht
  let t := {v with pc := v.pc+1,output := v.output ++ [(v.mem 4).toNat]}
  have hj : P[t.pc]? = some (.word (.jmp exit)) := by
    change P[u.pc+2]? = _
    rw [pu,pc];exact hP 6 (by simp [pairCode])
  have hj' := jump_pair (x := t) corpus hj
  have hlast := ((hu.chain hv').chain ht').chain hj'
  have hs : (v.mem 4).toNat = (x.mem hi).toNat - 1 := by
    change (u.mem 4).toNat = _
    rw [mu,MachineLemmas.toNat_sub_of_le _ _ (by omega),hone]
  change Sends P corpus keepPair x {t with pc := exit} 4 [(u.mem lo).toNat,(v.mem 4).toNat] at hlast
  rw [hs,hu.last.2 lo hlo] at hlast
  exact ⟨_,hlast,rfl⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {b exit lo hi : ℕ}
theorem pair_run (corpus : Corpus) (hP : s4b_AtO P b (pairCode b exit lo hi))
    (pc : x.pc = b) (hw : 1 ≤ w) (hlo : lo ≠ 4) (hhi : hi ≠ 4) (hone : (x.mem 5).toNat = 1)
    (h : (x.mem lo).toNat ≤ (x.mem hi).toNat) (hs : (x.mem hi).toNat < 2^(w-1)) :
    ∃ y, Sends P corpus keepPair x y 6
      (encode (intervals (x.mem lo).toNat ((x.mem hi).toNat - (x.mem lo).toNat))) ∧
      y.pc = exit := by
  have h0 : P[x.pc]? = some (.word (.sub 4 lo hi)) := by
    rw [pc];exact hP 0 (by simp [pairCode])
  obtain ⟨u,hu,pu,mu⟩ := sub_pair (x := x) corpus h0
  have h1 : P[u.pc]? = some (.word (.bltz 4 (b+3))) := by
    rw [pu,pc];exact hP 1 (by simp [pairCode])
  rcases h.eq_or_lt with he|hlt
  · have hf := fallMove (x := u) corpus h1
      (by rw [mu];exact s4b_msb_sub_ge _ _ he.ge (he.trans_lt hs))
    let v := {u with pc := u.pc+1}
    have hv : Sends P corpus keepPair u v 1 [] := hf.sends (fun _ _ => rfl)
    have hj : P[v.pc]? = some (.word (.jmp exit)) := by
      change P[u.pc+1]? = _
      rw [pu,pc];exact hP 2 (by simp [pairCode])
    have hlast := (hu.chain hv).chain (jump_pair (x := v) corpus hj)
    simp only [he,Nat.sub_self,intervals,if_true,encode,List.flatMap_nil]
    exact ⟨_,hlast.weaken (fun _ hk => hk) (by decide),rfl⟩
  · have ht := takeMove (x := u) corpus h1 (by rw [mu];exact s4b_msb_sub_lt _ _ hw hlt hs)
    let v := {u with pc := b+3}
    have hv : Sends P corpus keepPair x v 2 [] :=
      hu.chain (ht.sends (K := keepPair) (fun _ _ => rfl))
    have h5 : (v.mem 5).toNat = 1 := by rw [hv.last.2 5 (by simp [keepPair]),hone]
    have hh : (v.mem lo).toNat < (v.mem hi).toNat := by
      rw [hv.last.2 lo hlo,hv.last.2 hi hhi]
      exact hlt
    obtain ⟨z,hz,pz⟩ := pair_body corpus hP (x := v) rfl hlo h5 hh
    rw [hv.last.2 lo hlo,hv.last.2 hi hhi] at hz
    refine ⟨z,?_,pz⟩
    rw [intervals,if_neg (by omega),s4b_encode_cons,s4b_encode_nil]
    simp only [Nat.add_sub_of_le h]
    exact hv.chain hz
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {b exit : ℕ}
theorem at_left {u v : List Instr} (h : s4b_AtO P b (u++v)) : s4b_AtO P b u := by
  intro i hi
  exact (h i (by simp;omega)).trans (by rw [List.getElem_append_left hi])
theorem at_right {u v : List Instr} (h : s4b_AtO P b (u++v)) : s4b_AtO P (b+u.length) v := by
  intro i hi
  have hx := h (u.length+i) (by simp;omega)
  rw [List.getElem_append_right (by omega),← Nat.add_assoc] at hx
  simpa only [Nat.add_sub_cancel_left] using hx
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {b exit : ℕ}
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open WeightedGroups ErrataBuckets ErrataDivergence S2
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open WeightedGroups ErrataBuckets ErrataDivergence S2
variable {P : OracleProgram} {x : Config w} {b p exit : ℕ}
theorem direct_run (corpus : Corpus) (hP : s4b_AtO P b (directCode b exit))
    (db : List Entry) (pat : Word) (off : ℕ)
    (hw : 1 ≤ w) (hp : 128 ≤ p) (hs : p + (10*db.length+5) ≤ 2^w)
    (hbase : off + db.length < 2^(w-1))
    (hlen : pat.length < 2^(w-1)) (href : (Fast.ref db).length < 2^(w-1))
    (hpc : x.pc = b) (hr : Ready x.mem (Fast.cut db pat) x) (hptr : (x.mem 1).toNat = p)
    (h11 : (x.mem 11).toNat = pat.length) (h12 : (x.mem 12).toNat = off+db.length)
    (ht : Tape x.mem p (tapeOf w p off (weights (Fast.groups db)))) :
    ∃ y, Sends P corpus protectedCell x y (9*Fast.depth db.length+22)
      (encode (shiftBy off (Fast.primary db pat))) ∧ y.pc = exit :=
  DynApproxIdx.Main.static_errata_native_primary.2 P corpus b exit hP db pat off w p x hw hp hs hbase hlen href hpc hr hptr h11 h12 ht
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
end

-- DescriptorFinal
section
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataDivergence
theorem lcp_nil_left (v : Word) : lcp [] v = 0 := by
  cases v <;> first | rfl | simp [lcp]
theorem lcp_nil_right (u : Word) : lcp u [] = 0 := by
  cases u <;> first | rfl | simp [lcp]
theorem lcp_cons_cons (x y : ℕ) (xs ys : Word) :
    lcp (x :: xs) (y :: ys) = if x = y then 1 + lcp xs ys else 0 := by
  first | rfl | simp [lcp]
theorem lcp_le_left : ∀ u v : Word, lcp u v ≤ u.length
  | [], v => by rw [lcp_nil_left]; exact Nat.zero_le _
  | x :: xs, [] => by rw [lcp_nil_right]; exact Nat.zero_le _
  | x :: xs, y :: ys => by
    rw [lcp_cons_cons]
    have ih := lcp_le_left xs ys
    split_ifs
    · simp only [List.length_cons]; omega
    · exact Nat.zero_le _
theorem lcp_le_right : ∀ u v : Word, lcp u v ≤ v.length
  | [], v => by rw [lcp_nil_left]; exact Nat.zero_le _
  | x :: xs, [] => by rw [lcp_nil_right]; exact Nat.zero_le _
  | x :: xs, y :: ys => by
    rw [lcp_cons_cons]
    have ih := lcp_le_right xs ys
    split_ifs
    · simp only [List.length_cons]; omega
    · exact Nat.zero_le _
theorem lcp_comm : ∀ u v : Word, lcp u v = lcp v u
  | [], v => by rw [lcp_nil_left, lcp_nil_right]
  | x :: xs, [] => by rw [lcp_nil_right, lcp_nil_left]
  | x :: xs, y :: ys => by
    rw [lcp_cons_cons x y xs ys, lcp_cons_cons y x ys xs, lcp_comm xs ys]
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬ y = x := fun e => h e.symm
      simp [h, h']
theorem lcp_take_take : ∀ (a b : Word) (n n' : ℕ),
    lcp (a.take n) (b.take n') = min (min n n') (lcp a b)
  | [], b, n, n' => by
    simp only [List.take_nil, lcp_nil_left] <;> omega
  | x :: xs, [], n, n' => by
    simp only [List.take_nil, lcp_nil_right] <;> omega
  | x :: xs, y :: ys, 0, n' => by
    simp only [List.take_zero, lcp_nil_left] <;> omega
  | x :: xs, y :: ys, n + 1, 0 => by
    simp only [List.take_zero, lcp_nil_right] <;> omega
  | x :: xs, y :: ys, n + 1, n' + 1 => by
    rw [List.take_succ_cons, List.take_succ_cons, lcp_cons_cons x y (xs.take n) (ys.take n'),
      lcp_cons_cons x y xs ys, lcp_take_take xs ys n n']
    split_ifs <;> omega
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
namespace Cost
end Cost
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.ErrataCosts
end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
theorem Desc.valid_nil (src : ℕ → List ℕ) : Desc.Valid src ([] : Desc) := by
  intro s hs
  simp at hs
theorem Desc.valid_cons (src : ℕ → List ℕ) (s : Seg) (D : Desc) :
    Desc.Valid src (s :: D) ↔ s.Valid src ∧ D.Valid src := by
  constructor
  · intro h
    exact ⟨h s (by simp), fun t ht => h t (by simp [ht])⟩
  · rintro ⟨h1, h2⟩ t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h1
    · exact h2 t ht
theorem Desc.word_nil (src : ℕ → List ℕ) : Desc.word src ([] : Desc) = [] := by
  simp [Desc.word]
theorem Desc.word_cons (src : ℕ → List ℕ) (s : Seg) (D : Desc) :
    Desc.word src (s :: D) = s.word src ++ Desc.word src D := by
  simp [Desc.word]
theorem Seg.word_length (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) :
    (s.word src).length = s.n := by
  cases s with
  | span h o l =>
    simp only [Seg.Valid] at hv
    simp only [Seg.word, Seg.n, List.length_take, List.length_drop]
    omega
  | lit a => simp [Seg.word, Seg.n]
theorem Seg.len_eq_n (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) : s.len src = s.n :=
  Seg.word_length src s hv
theorem Seg.word_empty (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (h0 : s.n = 0) :
    s.word src = [] := by
  have hl := Seg.word_length src s hv
  rw [h0] at hl
  exact List.eq_nil_of_length_eq_zero hl
theorem Desc.word_length (src : ℕ → List ℕ) :
    ∀ D : Desc, D.Valid src → (D.word src).length = D.total
  | [], _ => by simp [Desc.word, Desc.total]
  | s :: D, hv => by
    have hs : s.Valid src := ((Desc.valid_cons src s D).1 hv).1
    have hD : Desc.Valid src D := ((Desc.valid_cons src s D).1 hv).2
    have ih := Desc.word_length src D hD
    rw [Desc.word_cons, List.length_append, Seg.word_length src s hs, ih]
    simp [Desc.total]
theorem Seg.Valid.cut (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (d : ℕ) (hd : d ≤ s.n) :
    (Seg.cut d s).Valid src := by
  cases s with
  | span h o l =>
    simp only [Seg.Valid] at hv
    simp only [Seg.n] at hd
    simp only [Seg.cut, Seg.Valid]
    omega
  | lit a =>
    simp only [Seg.cut]
    split_ifs
    · simp [Seg.Valid]
    · simp [Seg.Valid]
theorem Seg.Valid.rest (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (d : ℕ) (hd : d ≤ s.n) :
    (Seg.rest d s).Valid src := by
  cases s with
  | span h o l =>
    simp only [Seg.Valid] at hv
    simp only [Seg.n] at hd
    simp only [Seg.rest, Seg.Valid]
    omega
  | lit a => simp [Seg.rest, Seg.Valid]
theorem Seg.word_rest_valid (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (d : ℕ)
    (hd : d < s.n) : (Seg.rest d s).word src = (s.word src).drop d :=
  Seg.word_rest src s d (by rw [Seg.len_eq_n src s hv]; exact hd)
theorem lceD_eq (src : ℕ → List ℕ) :
    ∀ (D E : Desc), D.Valid src → E.Valid src →
      lceD src D E = lcp (D.word src) (E.word src) :=
  DynApproxIdx.Main.static_errata_descriptor_lce.1 src
theorem descAt_spec (src : ℕ → List ℕ) :
    ∀ (D : Desc) (i : ℕ), Desc.Valid src D → (descAt src D i).1 = (Desc.word src D)[i]?
  | [], i, _ => by simp [descAt, Desc.word]
  | s :: D, i, hv => by
    have hs : s.Valid src := ((Desc.valid_cons src s D).1 hv).1
    have hD : Desc.Valid src D := ((Desc.valid_cons src s D).1 hv).2
    have hsl := Seg.word_length src s hs
    rw [Desc.word_cons src s D]
    by_cases hi : i < s.n
    · have hlt : i < (s.word src).length := by omega
      rw [List.getElem?_append_left hlt]
      cases s with
      | span h o l =>
        simp only [Seg.Valid] at hs
        simp only [Seg.n] at hi
        have e : (descAt src (Seg.span h o l :: D) i).1 = some (pletter src h (o + i)) := by
          simp [descAt, Seg.n, hi]
        rw [e]
        simp only [Seg.word]
        rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
        have hb : o + i < (src h).length := by omega
        simp [pletter, List.getElem?_eq_getElem hb]
      | lit a =>
        simp only [Seg.n] at hi
        have h0 : i = 0 := by omega
        subst h0
        simp [descAt, Seg.n, Seg.word]
    · have hge : (s.word src).length ≤ i := by omega
      rw [List.getElem?_append_right hge, hsl]
      have e : (descAt src (s :: D) i).1 = (descAt src D (i - s.n)).1 := by
        simp [descAt, hi]
      rw [e]
      exact descAt_spec src D (i - s.n) hD
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b (lexLe lexLe_iff_lcp)
theorem ad_word_length (src : ℕ → List ℕ) (D : Desc) (hD : D.Valid src) :
    (D.word src).length = D.total := by
  first
    | exact Desc.word_length hD
    | exact Desc.word_length src D hD
    | exact Desc.word_length D hD
    | exact Desc.word_length _ _ hD
theorem ad_lceD (src : ℕ → List ℕ) (D E : Desc) (hD : D.Valid src) (hE : E.Valid src) :
    lceD src D E = lcp (D.word src) (E.word src) := by
  first
    | exact lceD_eq hD hE
    | exact lceD_eq src D E hD hE
    | exact lceD_eq D E hD hE
    | exact lceD_eq _ _ _ hD hE
theorem ad_descAt (src : ℕ → List ℕ) (D : Desc) (hD : D.Valid src) (i : ℕ) :
    (descAt src D i).1 = (D.word src)[i]? := by
  first
    | exact descAt_spec src D i hD
    | exact descAt_spec hD i
    | exact descAt_spec src D hD i
    | exact descAt_spec D hD i
    | exact descAt_spec _ _ hD i
theorem ad_lcp_comm (u v : Word) : lcp u v = lcp v u := by
  first
    | exact lcp_comm u v
    | exact lcp_comm
theorem isPreW_iff_lcp : ∀ p s : Word, isPreW p s = true ↔ lcp p s = p.length
  | [], s => by simp [isPreW, lcp]
  | a :: p, [] => by
    have e : lcp (a :: p) [] = 0 := by simp [lcp]
    constructor
    · intro h; simp [isPreW] at h
    · intro h
      rw [e, List.length_cons] at h
      omega
  | a :: p, b :: s => by
    by_cases hab : a = b
    · subst hab
      have e : lcp (a :: p) (a :: s) = lcp p s + 1 := by
        rw [lcp, if_pos rfl]; omega
      have e2 : isPreW (a :: p) (a :: s) = isPreW p s := by simp [isPreW]
      rw [e, e2, isPreW_iff_lcp p s, List.length_cons]
      constructor <;> intro h <;> omega
    · have e : lcp (a :: p) (b :: s) = 0 := by simp [lcp, hab]
      have e2 : isPreW (a :: p) (b :: s) = false := by simp [isPreW, hab]
      rw [e, e2]
      constructor
      · intro h; simp at h
      · intro h
        rw [List.length_cons] at h
        omega
theorem lexLetters_iff (x y : Option ℕ) (c n : ℕ) (hne : c ≠ n) :
    lexLetters x y = true ↔ (c = n ∨ ∃ a b, x = some a ∧ y = some b ∧ a < b) := by
  cases x with
  | none =>
    constructor
    · intro h; simp [lexLetters] at h
    · rintro (h | ⟨a, b, ha, _, _⟩)
      · exact absurd h hne
      · simp at ha
  | some a =>
    cases y with
    | none =>
      constructor
      · intro h; simp [lexLetters] at h
      · rintro (h | ⟨a', b, _, hb, _⟩)
        · exact absurd h hne
        · simp at hb
    | some b =>
      constructor
      · intro h
        right
        exact ⟨a, b, rfl, rfl, by simpa [lexLetters] using h⟩
      · rintro (h | ⟨a', b', ha, hb, hab⟩)
        · exact absurd h hne
        · have h1 : a = a' := by simpa using ha
          have h2 : b = b' := by simpa using hb
          subst h1
          subst h2
          simp [lexLetters, hab]
theorem lexTail_val (src : ℕ → List ℕ) (D E : Desc) (hD : D.Valid src) (hE : E.Valid src)
    (c : ℕ) (hc : c = lcp (D.word src) (E.word src)) :
    (lexTail src D E c).1 = lexLe (D.word src) (E.word src) := by
  have hl : (D.word src).length = D.total := ad_word_length src D hD
  have key := lexLe_iff_lcp (D.word src) (E.word src)
  rw [← hc] at key
  by_cases h : c = D.total
  · have h1 : lexLe (D.word src) (E.word src) = true := key.mpr (Or.inl (by omega))
    simp [lexTail, h, h1]
  · have hne : c ≠ (D.word src).length := by omega
    unfold lexTail
    rw [if_neg h]
    show lexLetters (descAt src D c).1 (descAt src E c).1 = lexLe (D.word src) (E.word src)
    rw [ad_descAt src D hD c, ad_descAt src E hE c]
    rw [Bool.eq_iff_iff, lexLetters_iff _ _ c (D.word src).length hne, key]
    simp [List.head?_drop]
theorem clsTail_val (src : ℕ → List ℕ) (p s : Desc) (hp : p.Valid src) (hs : s.Valid src)
    (c : ℕ) (hc : c = lcp (p.word src) (s.word src)) :
    (clsTail src p s c).1 = clsW (p.word src) (s.word src) := by
  have hl : (p.word src).length = p.total := ad_word_length src p hp
  have hnP : isPreW (p.word src) (s.word src) = true ↔ c = p.total := by
    rw [isPreW_iff_lcp, ← hc, hl]
  have hL : (lexTail src s p c).1 = lexLe (s.word src) (p.word src) :=
    lexTail_val src s p hs hp c (by rw [hc]; exact ad_lcp_comm _ _)
  by_cases h : c = p.total
  · have h2 : isPreW (p.word src) (s.word src) = true := hnP.mpr h
    simp [clsTail, clsW, h, h2]
  · have h2 : ¬ isPreW (p.word src) (s.word src) = true := fun h' => h (hnP.mp h')
    by_cases hx : lexLe (s.word src) (p.word src) = true
    · simp [clsTail, clsW, h, h2, hL, hx]
    · simp [clsTail, clsW, h, h2, hL, hx]
theorem clsC_val (src : ℕ → List ℕ) (p s : Desc) (hp : p.Valid src) (hs : s.Valid src) :
    (clsC src p s).1 = clsW (p.word src) (s.word src) :=
  clsTail_val src p s hp hs _ (ad_lceD src p s hp hs)
theorem bsearchC_nil (P : ℕ → Bool) (lo hi : ℕ) (h : ¬ lo < hi) :
    bsearchC P lo hi = (lo, 0) := by
  rw [bsearchC, dif_neg h]
theorem bsearchC_true (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = true) :
    bsearchC P lo hi = ((bsearchC P (lo + (hi - lo) / 2 + 1) hi).1,
      (bsearchC P (lo + (hi - lo) / 2 + 1) hi).2 + 1) := by
  rw [bsearchC, dif_pos h, if_pos hp]
theorem bsearchC_false (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = false) :
    bsearchC P lo hi = ((bsearchC P lo (lo + (hi - lo) / 2)).1,
      (bsearchC P lo (lo + (hi - lo) / 2)).2 + 1) := by
  have hn : ¬ (P (lo + (hi - lo) / 2) = true) := by simp [hp]
  rw [bsearchC, dif_pos h, if_neg hn]
theorem bsearchC_true_fst (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = true) :
    (bsearchC P lo hi).1 = (bsearchC P (lo + (hi - lo) / 2 + 1) hi).1 :=
  by rw [bsearchC_true P lo hi h hp]
theorem bsearchC_true_snd (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = true) :
    (bsearchC P lo hi).2 = (bsearchC P (lo + (hi - lo) / 2 + 1) hi).2 + 1 :=
  congrArg Prod.snd (bsearchC_true P lo hi h hp)
theorem bsearchC_false_fst (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = false) :
    (bsearchC P lo hi).1 = (bsearchC P lo (lo + (hi - lo) / 2)).1 :=
  by rw [bsearchC_false P lo hi h hp]
theorem bsearchC_false_snd (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = false) :
    (bsearchC P lo hi).2 = (bsearchC P lo (lo + (hi - lo) / 2)).2 + 1 :=
  congrArg Prod.snd (bsearchC_false P lo hi h hp)
theorem bsearchC_spec (P : ℕ → Bool) :
    ∀ (d lo hi : ℕ), hi - lo = d → lo ≤ hi →
      (∀ i j, lo ≤ i → i ≤ j → j < hi → P j = true → P i = true) →
      lo ≤ (bsearchC P lo hi).1 ∧ (bsearchC P lo hi).1 ≤ hi ∧
      (∀ j, lo ≤ j → j < (bsearchC P lo hi).1 → P j = true) ∧
      ((bsearchC P lo hi).1 < hi → P (bsearchC P lo hi).1 = false) := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih lo hi hd hle hmono
  by_cases h : lo < hi
  · have hm1 : lo ≤ lo + (hi - lo) / 2 := by omega
    have hm2 : lo + (hi - lo) / 2 < hi := by omega
    by_cases hp : P (lo + (hi - lo) / 2) = true
    · obtain ⟨a1, a2, a3, a4⟩ := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega)
        (lo + (hi - lo) / 2 + 1) hi rfl (by omega)
        (fun i j hi' hij hj => hmono i j (by omega) hij hj)
      rw [bsearchC_true_fst P lo hi h hp]
      refine ⟨by omega, a2, ?_, a4⟩
      intro j hj1 hj2
      by_cases hjm : j < lo + (hi - lo) / 2 + 1
      · exact hmono j (lo + (hi - lo) / 2) hj1 (by omega) hm2 hp
      · exact a3 j (by omega) hj2
    · have hpf : P (lo + (hi - lo) / 2) = false := by simpa using hp
      obtain ⟨a1, a2, a3, a4⟩ := ih (lo + (hi - lo) / 2 - lo) (by omega)
        lo (lo + (hi - lo) / 2) rfl hm1
        (fun i j hi' hij hj => hmono i j hi' hij (by omega))
      rw [bsearchC_false_fst P lo hi h hpf]
      refine ⟨a1, by omega, a3, ?_⟩
      intro hr
      by_cases hrm : (bsearchC P lo (lo + (hi - lo) / 2)).1 < lo + (hi - lo) / 2
      · exact a4 hrm
      · have e : (bsearchC P lo (lo + (hi - lo) / 2)).1 = lo + (hi - lo) / 2 := by omega
        rw [e]
        exact hpf
  · have hlo : lo = hi := by omega
    rw [bsearchC_nil P lo hi h]
    refine ⟨Nat.le_refl _, hle, ?_, ?_⟩
    · intro j hj1 hj2
      exact absurd hj2 (show ¬ j < lo by omega)
    · intro hr
      exact absurd hr h
theorem bsearchC_count (P : ℕ → Bool) : ∀ (c lo hi : ℕ), hi - lo < 2 ^ c →
    (bsearchC P lo hi).2 ≤ c := by
  intro c
  induction c with
  | zero =>
    intro lo hi h
    have h1 : (2 : ℕ) ^ 0 = 1 := by norm_num
    have hlt : ¬ lo < hi := by omega
    simp [bsearchC_nil P lo hi hlt]
  | succ c ih =>
    intro lo hi h
    have h2 : (2 : ℕ) ^ (c + 1) = 2 * 2 ^ c := by ring
    by_cases hlt : lo < hi
    · have hm1 : lo ≤ lo + (hi - lo) / 2 := by omega
      by_cases hp : P (lo + (hi - lo) / 2) = true
      · rw [bsearchC_true_snd P lo hi hlt hp]
        have := ih (lo + (hi - lo) / 2 + 1) hi (by omega)
        omega
      · have hpf : P (lo + (hi - lo) / 2) = false := by simpa using hp
        rw [bsearchC_false_snd P lo hi hlt hpf]
        have := ih lo (lo + (hi - lo) / 2) (by omega)
        omega
    · simp [bsearchC_nil P lo hi hlt]
theorem bsearchC_count_log (P : ℕ → Bool) (lo hi : ℕ) :
    (bsearchC P lo hi).2 ≤ Nat.log 2 (hi - lo) + 1 :=
  bsearchC_count P (Nat.log 2 (hi - lo) + 1) lo hi (Nat.lt_pow_succ_log_self (by norm_num) _)
theorem bsearchK_nil (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : ¬ lo < hi) :
    bsearchK P lo hi = (lo, Cost.zero) := by
  rw [bsearchK, dif_neg h]
theorem bsearchK_true (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = true) :
    bsearchK P lo hi = ((bsearchK P (lo + (hi - lo) / 2 + 1) hi).1,
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P (lo + (hi - lo) / 2 + 1) hi).2) := by
  rw [bsearchK, dif_pos h, if_pos hp]
theorem bsearchK_false (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = false) :
    bsearchK P lo hi = ((bsearchK P lo (lo + (hi - lo) / 2)).1,
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P lo (lo + (hi - lo) / 2)).2) := by
  have hn : ¬ ((P (lo + (hi - lo) / 2)).1 = true) := by simp [hp]
  rw [bsearchK, dif_pos h, if_neg hn]
theorem bsearchK_true_fst (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = true) :
    (bsearchK P lo hi).1 = (bsearchK P (lo + (hi - lo) / 2 + 1) hi).1 :=
  by rw [bsearchK_true P lo hi h hp]
theorem bsearchK_true_snd (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = true) :
    (bsearchK P lo hi).2 =
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P (lo + (hi - lo) / 2 + 1) hi).2 :=
  congrArg Prod.snd (bsearchK_true P lo hi h hp)
theorem bsearchK_false_fst (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = false) :
    (bsearchK P lo hi).1 = (bsearchK P lo (lo + (hi - lo) / 2)).1 :=
  by rw [bsearchK_false P lo hi h hp]
theorem bsearchK_false_snd (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = false) :
    (bsearchK P lo hi).2 =
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P lo (lo + (hi - lo) / 2)).2 :=
  congrArg Prod.snd (bsearchK_false P lo hi h hp)
theorem bsearchK_link (P : ℕ → Bool × Cost) (f : Cost → ℕ)
    (hadd : ∀ x y, f (Cost.add x y) = f x + f y) (hz : f Cost.zero = 0) (b : ℕ)
    (hb : ∀ i, f (P i).2 ≤ b) :
    ∀ (d lo hi : ℕ), hi - lo = d →
      (bsearchK P lo hi).1 = (bsearchC (fun i => (P i).1) lo hi).1 ∧
      f (bsearchK P lo hi).2 ≤ (bsearchC (fun i => (P i).1) lo hi).2 * b := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih lo hi hd
  by_cases h : lo < hi
  · by_cases hp : (P (lo + (hi - lo) / 2)).1 = true
    · obtain ⟨i1, i2⟩ := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega)
        (lo + (hi - lo) / 2 + 1) hi rfl
      rw [bsearchK_true_fst P lo hi h hp, bsearchK_true_snd P lo hi h hp,
        bsearchC_true_fst (fun i => (P i).1) lo hi h hp,
        bsearchC_true_snd (fun i => (P i).1) lo hi h hp]
      refine ⟨i1, ?_⟩
      rw [hadd, Nat.add_mul, Nat.one_mul]
      have := hb (lo + (hi - lo) / 2)
      omega
    · have hpf : (P (lo + (hi - lo) / 2)).1 = false := by simpa using hp
      obtain ⟨i1, i2⟩ := ih (lo + (hi - lo) / 2 - lo) (by omega) lo (lo + (hi - lo) / 2) rfl
      rw [bsearchK_false_fst P lo hi h hpf, bsearchK_false_snd P lo hi h hpf,
        bsearchC_false_fst (fun i => (P i).1) lo hi h hpf,
        bsearchC_false_snd (fun i => (P i).1) lo hi h hpf]
      refine ⟨i1, ?_⟩
      rw [hadd, Nat.add_mul, Nat.one_mul]
      have := hb (lo + (hi - lo) / 2)
      omega
  · rw [bsearchK_nil P lo hi h, bsearchC_nil (fun i => (P i).1) lo hi h]
    refine ⟨rfl, ?_⟩
    simp [hz]
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b
  (lexLe isPre cls cls_mono clsBlk fBlk split3_cls sortRows sortRows_pairwise zeroEmitD zeroLabD)
theorem isPreW_eq_isPre : ∀ p s : Word, isPreW p s = isPre p s
  | [], s => by simp [isPreW, isPre]
  | a :: p, [] => by simp [isPreW, isPre]
  | a :: p, b :: s => by simp [isPreW, isPre, isPreW_eq_isPre p s]
theorem clsW_eq_cls (p s : Word) : clsW p s = cls p s := by
  unfold clsW cls
  rw [isPreW_eq_isPre]
theorem sorted_cls_pairwise (P : Word) (xs : List Entry) :
    (sortRows xs).Pairwise (fun x y => cls P x.2 ≤ cls P y.2) :=
  (sortRows_pairwise xs).imp (fun h => cls_mono P _ _ h)
theorem rowDesc_of_getElem? (T : List (ℕ × Desc)) (i : ℕ) (r : ℕ × Desc) (h : T[i]? = some r) :
    rowDesc T i = r.2 := by
  simp [rowDesc, h]
theorem rowDesc_of_none (T : List (ℕ × Desc)) (i : ℕ) (h : T[i]? = none) : rowDesc T i = [] := by
  simp [rowDesc, h]
theorem rowDesc_valid (src : ℕ → List ℕ) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (i : ℕ) : (rowDesc T i).Valid src := by
  rcases h : T[i]? with _ | r
  · rw [rowDesc_of_none T i h]
    exact fun s hs => by simp at hs
  · rw [rowDesc_of_getElem? T i r h]
    exact hT r (List.mem_of_getElem? h)
theorem rowsOf_getElem? (src : ℕ → List ℕ) (T : List (ℕ × Desc)) (i : ℕ) (x : ℕ × List ℕ)
    (hx : (rowsOf src T)[i]? = some x) :
    ∃ r, T[i]? = some r ∧ x = (r.1, r.2.word src) := by
  unfold rowsOf at hx
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨r, hr, hrx⟩ := hx
  exact ⟨r, hr, hrx.symm⟩
theorem rowsOf_length (src : ℕ → List ℕ) (T : List (ℕ × Desc)) :
    (rowsOf src T).length = T.length := by
  simp [rowsOf]
theorem PCls_fst (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (le i : ℕ) (x : ℕ × List ℕ) (hx : (rowsOf src T)[i]? = some x) :
    (PCls src p T le i).1 = decide (cls P x.2 ≤ le) := by
  obtain ⟨r, hr, rfl⟩ := rowsOf_getElem? src T i x hx
  have hv : (rowDesc T i).Valid src := rowDesc_valid src T hT i
  have e : rowDesc T i = r.2 := rowDesc_of_getElem? T i r hr
  show decide ((clsC src p (rowDesc T i)).1 ≤ le) = decide (cls P (r.2.word src) ≤ le)
  rw [clsC_val src p (rowDesc T i) hp hv, clsW_eq_cls, hpw, e]
theorem filter_len_of_first {α : Type} (Q : α → Bool) :
    ∀ (L : List α) (r : ℕ), r ≤ L.length →
      (∀ j, j < r → ∃ x, L[j]? = some x ∧ Q x = true) →
      (∀ j, r ≤ j → ∀ x, L[j]? = some x → Q x = false) →
      (L.filter Q).length = r := by
  intro L
  induction L with
  | nil =>
    intro r hr _ _
    simp at hr
    simp [hr]
  | cons x L ih =>
    intro r hr h1 h2
    cases r with
    | zero =>
      have hx : Q x = false := h2 0 (Nat.le_refl 0) x (by simp)
      have hL : ∀ y ∈ L, Q y = false := by
        intro y hy
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hy
        exact h2 (n + 1) (by omega) y (by simpa using hn)
      have hnil : L.filter Q = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp [hL a ha]
      simp [List.filter_cons, hx, hnil]
    | succ r' =>
      obtain ⟨x', hx', hqx⟩ := h1 0 (by omega)
      have hxx : x = x' := by simpa using hx'
      subst hxx
      have ih' := ih r' (by simp at hr; omega)
        (fun j hj => by
          obtain ⟨y, hy, hq⟩ := h1 (j + 1) (by omega)
          exact ⟨y, by simpa using hy, hq⟩)
        (fun j hj y hy => h2 (j + 1) (by omega) y (by simpa using hy))
      simp [List.filter_cons, hqx, ih']
theorem search_eq_filter_len (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) (le : ℕ) :
    (bsearchC (fun i => (PCls src p T le i).1) 0 T.length).1 =
      ((sortRows xs).filter (fun e => decide (cls P e.2 ≤ le))).length := by
  have hpair := sorted_cls_pairwise P xs
  generalize hL : sortRows xs = L at hs hpair ⊢
  have hn : L.length = T.length := by rw [← hs]; exact rowsOf_length src T
  have fact : ∀ i x, L[i]? = some x → (PCls src p T le i).1 = decide (cls P x.2 ≤ le) := by
    intro i x hx
    rw [← hs] at hx
    exact PCls_fst src p P hp hpw T hT le i x hx
  have mono : ∀ i j, 0 ≤ i → i ≤ j → j < T.length →
      (PCls src p T le j).1 = true → (PCls src p T le i).1 = true := by
    intro i j _ hij hj hpj
    have hjL : j < L.length := by omega
    have hiL : i < L.length := by omega
    have hxj : L[j]? = some L[j] := List.getElem?_eq_getElem hjL
    have hxi : L[i]? = some L[i] := List.getElem?_eq_getElem hiL
    rw [fact j _ hxj] at hpj
    rw [fact i _ hxi]
    simp only [decide_eq_true_eq] at hpj ⊢
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h
      exact hpj
    · have hc : cls P L[i].2 ≤ cls P L[j].2 :=
        List.pairwise_iff_getElem.mp hpair i j hiL hjL h
      omega
  obtain ⟨_, hr_le, hpre, hfirst⟩ :=
    bsearchC_spec (fun i => (PCls src p T le i).1) (T.length - 0) 0 T.length rfl
      (Nat.zero_le _) mono
  generalize hr : (bsearchC (fun i => (PCls src p T le i).1) 0 T.length).1 = r at hr_le hpre hfirst ⊢
  symm
  refine filter_len_of_first (fun e : ℕ × List ℕ => decide (cls P e.2 ≤ le)) L r
    (by omega) ?_ ?_
  · intro j hj
    have hjL : j < L.length := by omega
    refine ⟨L[j], List.getElem?_eq_getElem hjL, ?_⟩
    have h1 : (PCls src p T le j).1 = true := hpre j (Nat.zero_le _) hj
    rw [fact j _ (List.getElem?_eq_getElem hjL)] at h1
    exact h1
  · intro j hj x hx
    obtain ⟨hjL, _⟩ := List.getElem?_eq_some_iff.mp hx
    by_contra hne
    have hq : cls P x.2 ≤ le := by simpa using hne
    have hPj : (PCls src p T le j).1 = true := by
      rw [fact j x hx]
      simpa using hq
    have hrj := mono r j (Nat.zero_le _) hj (by omega) hPj
    have hf : (PCls src p T le r).1 = false := hfirst (by omega)
    rw [hf] at hrj
    exact absurd hrj (by simp)
theorem filter_len_le0 (P : Word) (L : List Entry) :
    (L.filter (fun e => decide (cls P e.2 ≤ 0))).length = (clsBlk P 0 L).length := by
  have h : L.filter (fun e => decide (cls P e.2 ≤ 0)) =
      L.filter (fun e => decide (cls P e.2 = 0)) :=
    List.filter_congr (fun e _ => by simp)
  have h2 : L.filter (fun e => decide (cls P e.2 = 0)) = clsBlk P 0 L := rfl
  rw [h, h2]
theorem filter_len_le1 (P : Word) (L : List Entry)
    (hL : L.Pairwise (fun x y => cls P x.2 ≤ cls P y.2)) :
    (L.filter (fun e => decide (cls P e.2 ≤ 1))).length =
      (clsBlk P 0 L).length + (clsBlk P 1 L).length := by
  have hs3 := split3_cls P L hL
  have f0 : (clsBlk P 0 L).filter (fun e => decide (cls P e.2 ≤ 1)) = clsBlk P 0 L := by
    rw [List.filter_eq_self]
    intro a ha
    unfold clsBlk fBlk at ha
    have h := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at h
    simp [h]
  have f1 : (clsBlk P 1 L).filter (fun e => decide (cls P e.2 ≤ 1)) = clsBlk P 1 L := by
    rw [List.filter_eq_self]
    intro a ha
    unfold clsBlk fBlk at ha
    have h := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at h
    simp [h]
  have f2 : (clsBlk P 2 L).filter (fun e => decide (cls P e.2 ≤ 1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    unfold clsBlk fBlk at ha
    have h := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at h
    simp [h]
  have e : L.filter (fun e => decide (cls P e.2 ≤ 1)) = clsBlk P 0 L ++ clsBlk P 1 L := by
    conv_lhs => rw [hs3]
    rw [List.filter_append, List.filter_append, f0, f1, f2, List.append_nil]
  rw [e, List.length_append]
theorem zeroLoK_fst (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) :
    (zeroLoK src p T).1 = (bsearchC (fun i => (PCls src p T 0 i).1) 0 T.length).1 :=
  (bsearchK_link (PCls src p T 0) (fun _ => 0) (by intro x y; rfl) rfl 0
    (fun _ => Nat.le_refl 0) (T.length - 0) 0 T.length rfl).1
theorem zeroHiK_fst (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) :
    (zeroHiK src p T).1 = (bsearchC (fun i => (PCls src p T 1 i).1) 0 T.length).1 :=
  (bsearchK_link (PCls src p T 1) (fun _ => 0) (by intro x y; rfl) rfl 0
    (fun _ => Nat.le_refl 0) (T.length - 0) 0 T.length rfl).1
theorem zeroLo_val (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) :
    (zeroLoK src p T).1 = (clsBlk P 0 (sortRows xs)).length := by
  rw [zeroLoK_fst, search_eq_filter_len src p P hp hpw T hT xs hs 0]
  exact filter_len_le0 P (sortRows xs)
theorem zeroHi_val (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) :
    (zeroHiK src p T).1 = (clsBlk P 0 (sortRows xs)).length + (clsBlk P 1 (sortRows xs)).length := by
  rw [zeroHiK_fst, search_eq_filter_len src p P hp hpw T hT xs hs 1]
  exact filter_len_le1 P (sortRows xs) (sorted_cls_pairwise P xs)
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.PairedStaticRectangles
end DynApproxIdx.Main.DescLCE
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2
inductive Reach (src : ℕ → List ℕ) (edit : Bool) : Bool → ℕ → Word → Prop
  | base (patternSide : Bool) (h : ℕ) : Reach src edit patternSide 0 (src h)
  | partTake {side : Bool} {e : ℕ} {w : Word} (d : ℕ) (a : Reach src edit side e w) :
      Reach src edit side e (w.take d)
  | partDrop {side : Bool} {e : ℕ} {w : Word} (d : ℕ) (a : Reach src edit side e w) :
      Reach src edit side e (w.drop d)
  | correction {side : Bool} {er e : ℕ} {r w v : Word} (a : Reach src edit false er r)
      (b : Reach src edit side e w) (hv : v ∈ if side then pc edit r w else dc edit r w) :
      Reach src edit side (e + 1) v
end DynApproxIdx.Main.DescLCE
end

-- LeafBase
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
def placed (P : OracleProgram) (b : ℕ) (code : OracleProgram) :=
  ∀ i (hi : i < code.length), P[b+i]? = some code[i]
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence
def Keep (i : ℕ) := (17 ≤ i ∧ i ≤ 31) ∨ 128 ≤ i
def Matches {w : ℕ} (x : Config w) (m : Mem) := ∀ i, i ≠ 127 → (x.mem i).toNat = m i
inductive Op where
  | one
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | div (i j : ℕ)
  | load (i : ℕ)
  | letter (i j : ℕ)
  | lce (i j k l : ℕ)
def Op.ins (d : ℕ) : Op → Instruction
  | .one => .word (.one d)
  | .add i j => .word (.add d i j)
  | .sub i j => .word (.sub d i j)
  | .div i j => .word (.udiv d i j)
  | .load i => .word (.load d i)
  | .letter i j => .letter d i j
  | .lce i j k l => .lce d i j k l
def Op.eval (C : Corpus) (m : Mem) : Op → ℕ
  | .one => 1
  | .add i j => m i + m j
  | .sub i j => m i - m j
  | .div i j => m i / m j
  | .load i => m (m i)
  | .letter i j => (wordAt C (m i))[m j]?.getD 0
  | .lce i j k l => lcp ((wordAt C (m i)).drop (m j)) ((wordAt C (m k)).drop (m l))
def Op.safe (m : Mem) : Op → Prop
  | .one => True
  | .add i j | .div i j | .letter i j => i ≠ 127 ∧ j ≠ 127
  | .sub i j => i ≠ 127 ∧ j ≠ 127 ∧ m j ≤ m i
  | .load i => i ≠ 127 ∧ 128 ≤ m i
  | .lce i j k l => i ≠ 127 ∧ j ≠ 127 ∧ k ≠ 127 ∧ l ≠ 127
inductive Slot where
 | set (d : ℕ) (op : Op) (next : ℕ)
 | lt (i j yes no : ℕ)
def Slot.code (addr : ℕ → ℕ) : Slot → OracleProgram
 | .set d op n => [op.ins d, .word (.jmp (addr n)), .word .halt]
 | .lt i j yes no => [.word (.sub 127 i j),.word (.bltz 127 (addr yes)),.word (.jmp (addr no))]
abbrev Graph := List Slot
def addr (b exit pc : ℕ) := if pc = 0 then exit else b + 3*(pc-1)
def program (g : Graph) (b exit : ℕ) := g.flatMap (Slot.code (addr b exit))
def Layout (P : OracleProgram) (g : Graph) (a : ℕ → ℕ) :=
 ∀ i s, g[i]? = some s → placed P (a (i+1)) (s.code a)
theorem layout (g : Graph) (P : OracleProgram) (b exit : ℕ) (h : placed P b (program g b exit)) :
    Layout P g (addr b exit) := by
  intro i s hi
  let a := addr b exit
  have aux (f : Graph) (k : ℕ) (hk : f[k]? = some s) :
      ∀ j, j < (s.code a).length → (f.flatMap (Slot.code a))[3*k+j]? = (s.code a)[j]? := by
    induction f generalizing k with
    | nil => simp at hk
    | cons t ts ih =>
      have ht : (t.code a).length = 3 := by cases t <;> rfl
      intro j hj
      cases k with
      | zero =>
        simp at hk
        subst t
        simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
        exact List.getElem?_append_left hj
      | succ k =>
        rw [List.flatMap_cons,List.getElem?_append_right (by rw [ht];omega),ht,show 3*(k+1)+j-3=3*k+j by omega]
        exact ih k (by simpa using hk) j hj
  intro j hj
  have hv := aux g i hi j hj
  rw [List.getElem?_eq_getElem hj] at hv
  obtain ⟨hu,he⟩ := List.getElem?_eq_some_iff.mp hv
  rw [addr, if_neg (by omega),Nat.add_sub_cancel, Nat.add_assoc]
  exact (h _ hu).trans (congrArg some he)
variable {w : ℕ} {x y : Config w} {P : OracleProgram} {C : Corpus} {m : Mem}
theorem one_step (hs : step P C x = y) (hn : ¬ Completed P x)
    (hi : y.input = x.input) (ho : y.output = x.output)
    (hk : ∀ i, Keep i → y.mem i = x.mem i) : Sends P C Keep x y 1 [] := by
  refine ⟨1,le_rfl,hs,?_,?_,by simpa using ho⟩
  · intro j hj
    have : j = 0 := by omega
    subst j; exact hn
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact ⟨rfl,fun _ _ => rfl⟩
  rw [show run P C x 1 = y from hs]
  exact ⟨hi,hk⟩
theorem write_step {d : ℕ} {v : BitVec w} (hs : step P C x = x.assign d v)
    (hn : ¬ Completed P x) (hd : ¬ Keep d) : Sends P C Keep x (x.assign d v) 1 [] :=
  one_step hs hn rfl rfl (fun i hi => assign_mem_ne x d i _ (by rintro rfl; contradiction))
theorem op_step (op : Op) (d : ℕ) (pc : P[x.pc]? = some (op.ins d))
    (hm : Matches x m) (hs : op.safe m) (hw : op.eval C m < 2^w) (hd : ¬ Keep d) :
    ∃ y, Sends P C Keep x y 1 [] ∧ y.pc = x.pc+1 ∧ Matches y (Function.update m d (op.eval C m)) := by
  suffices ∃ v : BitVec w, step P C x = x.assign d v ∧ ¬ Completed P x ∧ v.toNat = op.eval C m by
    obtain ⟨v,h,hn,hv⟩ := this
    refine ⟨_,write_step h hn hd,rfl,?_⟩
    intro j hj
    by_cases h : j = d
    · subst j;rw [assign_mem_self,Function.update_self,hv]
    rw [assign_mem_ne _ _ _ _ h,Function.update_of_ne h,hm _ hj]
  cases op <;> simp only [Op.ins] at pc <;> simp only [Op.safe] at hs <;> simp only [Op.eval] at hw ⊢
  case one =>
    refine ⟨1,?_,s4b_not_completed_at _ _ _ pc (by simp),MachineLemmas.toNat_one hw⟩
    rw [step_word _ _ _ _ pc]
    simp [DynBrooks.step,List.getElem?_map,pc,underlying]
  case add i j =>
    refine ⟨_,s4b_step_add _ _ _ _ _ _ pc,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    rw [MachineLemmas.toNat_add_of_lt _ _ (by rwa [hm _ hs.1,hm _ hs.2]),hm _ hs.1,hm _ hs.2]
  case sub i j =>
    refine ⟨_,s4b_step_sub _ _ _ _ _ _ pc,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    rw [MachineLemmas.toNat_sub_of_le _ _ (by rw [hm _ hs.1,hm _ hs.2.1];exact hs.2.2),hm _ hs.1,hm _ hs.2.1]
  case div i j =>
    refine ⟨x.mem i / x.mem j,?_,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    · rw [step_word _ _ _ _ pc]
      simp [DynBrooks.step,List.getElem?_map,pc,underlying,BitVec.udiv_eq]
    rw [BitVec.toNat_udiv,hm _ hs.1,hm _ hs.2]
  case load i =>
    refine ⟨x.mem (x.mem i).toNat,?_,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    · rw [step_word _ _ _ _ pc]
      simp [DynBrooks.step,List.getElem?_map,pc,underlying]
    rw [hm _ hs.1,hm _ (by have := hs.2;omega)]
  case letter i j =>
    refine ⟨BitVec.ofNat w ((wordAt C (m i))[m j]?.getD 0),?_,?_,by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw]⟩
    · simp [step,pc,hm _ hs.1,hm _ hs.2]
    rintro ⟨_,r,h⟩;simp [pc] at h
  case lce i j k l =>
    refine ⟨BitVec.ofNat w (lcp ((wordAt C (m i)).drop (m j)) ((wordAt C (m k)).drop (m l))),?_,?_,
      by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw]⟩
    · simp [step,pc,hm _ hs.1,hm _ hs.2.1,hm _ hs.2.2.1,hm _ hs.2.2.2]
    rintro ⟨_,r,h⟩;simp [pc] at h
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafPath
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence
def Path (g : Graph) (w : ℕ) (C : Corpus) (i j n : ℕ) (m : Mem) (Q : Mem → Prop) :=
  ∀ (P : OracleProgram) (a : ℕ → ℕ), Layout P g a → ∀ {x : Config w}, x.pc = a i → Matches x m →
    ∃ y m', Sends P C Keep x y n [] ∧ y.pc = a j ∧ Matches y m' ∧ Q m'
variable {g : Graph} {w i j k n t d r s yes no : ℕ} {C : Corpus} {m : Mem} {Q R : Mem → Prop}
theorem Path.stop (h : Q m) : Path g w C i i n m Q := by
  intro P a _ x hx hm
  refine ⟨x,m,⟨0,Nat.zero_le _,rfl,?_,?_,by simp⟩,hx,hm,h⟩
  · intro j hj;omega
  intro j hj
  have : j = 0 := by omega
  subst j;exact ⟨rfl,fun _ _ => rfl⟩
theorem Path.bind (h : Path g w C i j n m Q) (hn : n+t ≤ d)
    (f : ∀ m', Q m' → Path g w C j k t m' R) : Path g w C i k d m R := by
  intro P a ha x hx hm
  obtain ⟨y,u,hu,hy,hmu,hq⟩ := h P a ha hx hm
  obtain ⟨z,v,hv,hz,hmv,hr⟩ := f u hq P a ha hy hmu
  exact ⟨z,v,(hu.chain hv).weaken (fun _ h => h) hn,hz,hmv,hr⟩
theorem Path.map (h : Path g w C i j n m Q) (hn : n ≤ d) (f : ∀ m', Q m' → R m') :
    Path g w C i j d m R :=
  h.bind (t := 0) (by omega) fun m' h' => Path.stop (f m' h')
variable {P : OracleProgram} {x : Config w}
theorem jump (h : P[x.pc]? = some (.word (.jmp d))) :
    Sends P C Keep x {x with pc := d} 1 [] :=
  one_step (s4b_step_jmp _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp)) rfl rfl (fun _ _ => rfl)
theorem Path.write {op : Op} {v : ℕ} (h : g[i]? = some (.set d op k)) (hd : ¬ Keep d)
    (safe : op.safe m) (he : op.eval C m = v) (fit : v < 2^w) (hn : 2 ≤ n)
    (next : Path g w C k j (n-2) (Function.update m d v) Q) : Path g w C (i+1) j n m Q := by
  intro P a ha x hx hm
  have h0 : P[x.pc]? = some (op.ins d) := by rw [hx];exact ha i _ h 0 (by simp [Slot.code])
  obtain ⟨y,hy,py,my⟩ := op_step op d h0 hm safe (he.symm ▸ fit : op.eval C m < 2^w) hd
  rw [he] at my
  have h1 : P[y.pc]? = some (.word (.jmp (a k))) := by rw [py,hx];exact ha i _ h 1 (by simp [Slot.code])
  obtain ⟨z,m',hz,pz,mz,hq⟩ := next P a ha (x := {y with pc := a k}) rfl my
  exact ⟨z,m',((hy.chain (jump h1)).chain hz).weaken (fun _ h => h) (by omega),pz,mz,hq⟩
theorem Path.branch (h : g[i]? = some (.lt r s yes no)) (hr : r ≠ 127) (hs : s ≠ 127)
    (hw : 1 ≤ w) (hrw : m r < 2^(w-1)) (hsw : m s < 2^(w-1))
    (hk : (if m r < m s then yes else no) = k) (hn : 3 ≤ n)
    (next : Path g w C k j (n-3) m Q) : Path g w C (i+1) j n m Q := by
  intro P a ha x hx hm
  have h0 : P[x.pc]? = some (.word (.sub 127 r s)) := by rw [hx];exact ha i _ h 0 (by simp [Slot.code])
  let y := x.assign 127 (x.mem r - x.mem s)
  have hy : Sends P C Keep x y 1 [] := write_step (s4b_step_sub _ _ _ _ _ _ h0)
    (s4b_not_completed_at _ _ _ h0 (by simp)) (by simp [Keep])
  have my : Matches y m := by
    intro u hu;rw [show y.mem u = x.mem u from assign_mem_ne _ _ _ _ hu,hm _ hu]
  have py : y.pc = a (i+1)+1 := by change x.pc+1 = _;rw [hx]
  have h1 : P[y.pc]? = some (.word (.bltz 127 (a yes))) := by rw [py]; exact ha i _ h 1 (by simp [Slot.code])
  have h127 : y.mem 127 = x.mem r - x.mem s := assign_mem_self _ _ _
  have hn1 := s4b_not_completed_at _ _ _ h1 (by simp)
  have hv : Sends P C Keep y {y with pc := a k} 2 [] := by
    by_cases hl : m r < m s
    · rw [if_pos hl] at hk
      subst k
      have hh := s4b_step_bltz_taken P C y _ _ h1 (by rw [h127];exact s4b_msb_sub_lt _ _ hw (by rwa [hm _ hr,hm _ hs]) (by rwa [hm _ hs]))
      exact (one_step hh hn1 rfl rfl (fun _ _ => rfl)).weaken (fun _ h => h) (by decide)
    rw [if_neg hl] at hk
    subst k
    have hh := s4b_step_bltz_fall P C y _ _ h1 (by rw [h127];exact s4b_msb_sub_ge _ _ (by rw [hm _ hr,hm _ hs];omega) (by rwa [hm _ hr]))
    have h2 : P[y.pc+1]? = some (.word (.jmp (a no))) := by rw [py];exact ha i _ h 2 (by simp [Slot.code])
    exact (one_step hh hn1 rfl rfl (fun _ _ => rfl)).chain (jump (x := {y with pc := y.pc+1}) h2)
  obtain ⟨z,m',hz,pz,mz,hq⟩ := next P a ha (x := {y with pc := a k}) rfl my
  exact ⟨z,m',((hy.chain hv).chain hz).weaken (fun _ h => h) (by omega),pz,mz,hq⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafCode
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
def compare : Graph := [
 .set 60 (.sub 32 32) 2, .set 61 .one 3, .set 62 (.add 61 61) 4,
 .set 63 (.add 62 62) 5, .set 34 (.add 60 60) 6, .set 40 (.add 60 60) 7,
 .set 44 (.add 60 60) 8,
 .lt 40 61 9 19, .set 37 (.load 32) 10, .lt 37 61 59 11,
 .set 32 (.add 32 61) 12, .set 38 (.load 32) 13,
 .set 32 (.add 32 61) 14, .set 39 (.load 32) 15,
 .set 32 (.add 32 61) 16, .set 40 (.load 32) 17,
 .set 32 (.add 32 61) 8, .set 60 (.add 60 60) 8,
 .lt 44 61 20 30, .set 41 (.load 33) 21, .lt 41 61 60 22,
 .set 33 (.add 33 61) 23, .set 42 (.load 33) 24,
 .set 33 (.add 33 61) 25, .set 43 (.load 33) 26,
 .set 33 (.add 33 61) 27, .set 44 (.load 33) 28,
 .set 33 (.add 33 61) 19, .set 60 (.add 60 60) 19,
 .lt 37 62 31 45, .lt 41 62 32 45, .set 45 (.lce 38 39 42 43) 33,
 .lt 40 45 34 35, .set 45 (.add 40 60) 35, .lt 44 45 36 37,
 .set 45 (.add 44 60) 37, .lt 45 40 38 39, .lt 45 44 46 39,
 .set 34 (.add 34 45) 40, .set 39 (.add 39 45) 41, .set 43 (.add 43 45) 42,
 .set 40 (.sub 40 45) 43, .set 44 (.sub 44 45) 8, .set 60 (.add 60 60) 8,
 .set 45 (.add 60 60) 46,
 .lt 37 62 47 49, .set 48 (.add 39 45) 48, .set 46 (.letter 38 48) 50,
 .set 46 (.add 38 60) 50,
 .lt 41 62 51 53, .set 48 (.add 43 45) 52, .set 47 (.letter 42 48) 54,
 .set 47 (.add 42 60) 54,
 .lt 47 46 55 56, .set 34 (.add 34 45) 60, .lt 46 47 57 58,
 .set 34 (.add 34 45) 61, .set 45 .one 39,
 .set 35 .one 62, .set 35 (.add 60 60) 62, .set 35 (.add 62 60) 62 ]
def Const (m : Mem) := m 60 = 0 ∧ m 61 = 1 ∧ m 62 = 2 ∧ m 63 = 4
def Head (m : Mem) (r : ℕ) (s : Seg) :=
  m r = tag s ∧ m (r+1) = payload s ∧ m (r+2) = off s ∧ m (r+3) = s.n
def Frame (m z : Mem) (lo hi : ℕ) := ∀ i, i < lo ∨ hi < i → z i = m i
def End (m : Mem) (q c : ℕ) (z : Mem) := Frame m z 32 63 ∧ z 34 = q ∧ z 35 = c
variable {w r p : ℕ} {C : Corpus} {m z : Mem} {s : Seg} {D : Desc}
theorem Small.size (h : Small w C) : 4 < 2^(w-1) ∧ 2^(w-1) ≤ 2^w := by
  have e := h.1
  exact ⟨lt_of_lt_of_le (by decide : 4 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.pow_le_pow_right (by decide) (by omega)⟩
theorem Good.bounds (hs : Good w C s) (h : Small w C) :
    0 < tag s ∧ tag s ≤ 2 ∧ payload s < 2^(w-1) ∧ off s + s.n < 2^(w-1) := by
  cases s with
  | lit a => exact ⟨by simp [tag,off,Seg.n],by simp [tag,off,Seg.n],hs.2,lt_trans (by simp [tag,off,Seg.n]) h.size.1⟩
  | span i o n => exact ⟨by simp [tag,off,Seg.n],by simp [tag,off,Seg.n],hs.2,lt_of_le_of_lt hs.1 (h.2 i).1⟩
theorem Tape.bounds (h : Tape w C m p D) : 128 ≤ p ∧ p < 2^(w-1) := by
  induction D generalizing p with
  | nil => exact ⟨h.1,h.2.1⟩
  | cons a ds ih =>
    obtain ⟨hp,_,_,_,_,_,ht⟩ := h
    have := ih ht
    omega
theorem Tape.frame (h : Tape w C m p D) (hf : ∀ i ≥ 128, z i = m i) : Tape w C z p D := by
  induction D generalizing p with
  | nil => exact ⟨h.1,h.2.1,(hf _ h.1).trans h.2.2⟩
  | cons a ds ih =>
    obtain ⟨hp,h1,h2,h3,h4,hg,ht⟩ := h
    exact ⟨hp,(hf _ hp).trans h1,(hf _ (by omega)).trans h2,(hf _ (by omega)).trans h3,
      (hf _ (by omega)).trans h4,hg,ih ht⟩
theorem Frame.trans {l h : ℕ} {v : Mem} (f : Frame m z l h) (f' : Frame z v l h) :
    Frame m v l h := fun i hi => (f' i hi).trans (f i hi)
theorem Frame.sub {l h a b : ℕ} (f : Frame m z l h) (hl : a ≤ l) (hh : h ≤ b) :
    Frame m z a b := fun i hi => f i (by omega)
theorem Frame.const {l h : ℕ} (f : Frame m z l h) (hh : h < 60) (hc : Const m) : Const z := by
  unfold Const at *
  rw [f 60 (by omega),f 61 (by omega),f 62 (by omega),f 63 (by omega)]
  exact hc
theorem Frame.head {l h : ℕ} (f : Frame m z l h) (hd : r+3 < l ∨ h < r) (hc : Head m r s) :
    Head z r s := by
  unfold Head at *
  rw [f r (by omega),f (r+1) (by omega),f (r+2) (by omega),f (r+3) (by omega)]
  exact hc
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafLoad
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
theorem init (hw : Small w C) (m : Mem) :
    Path compare w C 1 8 14 m (fun z => Frame m z 34 63 ∧ Const z ∧ z 34 = 0 ∧ z 40 = 0 ∧ z 44 = 0) := by
  have h := hw.size
  apply Path.write (i := 0) (d := 60) (op := (.sub 32 32)) (k := 2) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 1) (d := 61) (op := .one) (k := 3) (v := 1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 2) (d := 62) (op := (.add 61 61)) (k := 4) (v := 2)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 3) (d := 63) (op := (.add 62 62)) (k := 5) (v := 4)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 4) (d := 34) (op := (.add 60 60)) (k := 6) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 5) (d := 40) (op := (.add 60 60)) (k := 7) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 6) (d := 44) (op := (.add 60 60)) (k := 8) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 34 by omega,show i ≠ 40 by omega,show i ≠ 44 by omega,show i ≠ 60 by omega,show i ≠ 61 by omega,show i ≠ 62 by omega,show i ≠ 63 by omega]
  · simp [Const,Function.update_apply]
theorem activeP (hw : Small w C) (hc : Const m) (h : 0 < m 40) (hh : m 40 < 2^(w-1)) :
    Path compare w C 8 19 3 m (fun z => z = m) := by
  have h1 := hc.2.1
  have hb := hw.size
  apply Path.branch (i := 7) (r := 40) (s := 61) (yes := 9) (no := 19) (k := 19)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split <;> omega
  · decide
  apply Path.stop; rfl
theorem emptyP (hw : Small w C) (hc : Const m) (hz : m 40 = 0)
    (ht : Tape w C m (m 32) []) :
    Path compare w C 8 62 10 m (End m (m 34) 1) := by
  have h1 := hc.2.1
  have h0 := hc.1
  have hb := hw.size
  have hp := ht.bounds
  have he := ht.2.2
  apply Path.branch (i := 7) (r := 40) (s := 61) (yes := 9) (no := 19) (k := 9)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · simp [Function.update_apply,h1,h0,hz,he] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 8) (d := 37) (op := (.load 32)) (k := 10) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h0,hz,he] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0,hz,he] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.branch (i := 9) (r := 37) (s := 61) (yes := 59) (no := 11) (k := 59)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · simp [Function.update_apply,h1,h0,hz,he] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 58) (d := 35) (op := .one) (k := 62) (v := 1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h0,hz,he] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0,hz,he] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 35 by omega,show i ≠ 37 by omega]
  · simp [Function.update_apply]
theorem refillP (hw : Small w C) (hc : Const m) (hz : m 40 = 0)
    (ht : Tape w C m (m 32) (s::D)) :
    Path compare w C 8 8 22 m (fun z =>
      (∀ i, i ≠ 32 → (i < 37 ∨ 40 < i) → z i = m i) ∧
      z 32 = m 32+4 ∧ Head z 37 s) := by
  have h1 := hc.2.1
  have hb := hw.size
  obtain ⟨hp,hk,hv,ho,hn,hg,ht'⟩ := ht
  have hb' := ht'.bounds
  have h := hg.bounds hw
  apply Path.branch (i := 7) (r := 40) (s := 61) (yes := 9) (no := 19) (k := 9)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 8) (d := 37) (op := (.load 32)) (k := 10) (v := tag s)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.branch (i := 9) (r := 37) (s := 61) (yes := 59) (no := 11) (k := 11)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 10) (d := 32) (op := (.add 32 61)) (k := 12) (v := m 32+1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 11) (d := 38) (op := (.load 32)) (k := 13) (v := payload s)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 12) (d := 32) (op := (.add 32 61)) (k := 14) (v := m 32+2)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 13) (d := 39) (op := (.load 32)) (k := 15) (v := off s)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 14) (d := 32) (op := (.add 32 61)) (k := 16) (v := m 32+3)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 15) (d := 40) (op := (.load 32)) (k := 17) (v := s.n)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 16) (d := 32) (op := (.add 32 61)) (k := 8) (v := m 32+4)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hne hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 37 by omega,show i ≠ 38 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega]
  · simp [Head,Function.update_apply]
theorem activeR (hw : Small w C) (hc : Const m) (h : 0 < m 44) (hh : m 44 < 2^(w-1)) :
    Path compare w C 19 30 3 m (fun z => z = m) := by
  have h1 := hc.2.1
  have hb := hw.size
  apply Path.branch (i := 18) (r := 44) (s := 61) (yes := 20) (no := 30) (k := 30)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split <;> omega
  · decide
  apply Path.stop; rfl
theorem emptyR (hw : Small w C) (hc : Const m) (hz : m 44 = 0)
    (ht : Tape w C m (m 33) []) :
    Path compare w C 19 62 10 m (End m (m 34) 0) := by
  have h1 := hc.2.1
  have h0 := hc.1
  have hb := hw.size
  have hp := ht.bounds
  have he := ht.2.2
  apply Path.branch (i := 18) (r := 44) (s := 61) (yes := 20) (no := 30) (k := 20)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · simp [Function.update_apply,h1,h0,hz,he] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 19) (d := 41) (op := (.load 33)) (k := 21) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h0,hz,he] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0,hz,he] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.branch (i := 20) (r := 41) (s := 61) (yes := 60) (no := 22) (k := 60)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0,hz,he]) <;> omega
  · simp [Function.update_apply,h1,h0,hz,he] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 59) (d := 35) (op := (.add 60 60)) (k := 62) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h0,hz,he] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0,hz,he] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 35 by omega,show i ≠ 41 by omega]
  · simp [Function.update_apply]
theorem refillR (hw : Small w C) (hc : Const m) (hz : m 44 = 0)
    (ht : Tape w C m (m 33) (s::D)) :
    Path compare w C 19 19 22 m (fun z =>
      (∀ i, i ≠ 33 → (i < 41 ∨ 44 < i) → z i = m i) ∧
      z 33 = m 33+4 ∧ Head z 41 s) := by
  have h1 := hc.2.1
  have hb := hw.size
  obtain ⟨hp,hk,hv,ho,hn,hg,ht'⟩ := ht
  have hb' := ht'.bounds
  have h := hg.bounds hw
  apply Path.branch (i := 18) (r := 44) (s := 61) (yes := 20) (no := 30) (k := 20)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 19) (d := 41) (op := (.load 33)) (k := 21) (v := tag s)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.branch (i := 20) (r := 41) (s := 61) (yes := 60) (no := 22) (k := 22)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 21) (d := 33) (op := (.add 33 61)) (k := 23) (v := m 33+1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 22) (d := 42) (op := (.load 33)) (k := 24) (v := payload s)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 23) (d := 33) (op := (.add 33 61)) (k := 25) (v := m 33+2)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 24) (d := 43) (op := (.load 33)) (k := 26) (v := off s)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 25) (d := 33) (op := (.add 33 61)) (k := 27) (v := m 33+3)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 26) (d := 44) (op := (.load 33)) (k := 28) (v := s.n)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 27) (d := 33) (op := (.add 33 61)) (k := 19) (v := m 33+4)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> omega
  · simp [Op.eval,Function.update_apply,h1,hz,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hne hi
    simp [Function.update_apply,show i ≠ 33 by omega,show i ≠ 41 by omega,show i ≠ 42 by omega,show i ≠ 43 by omega,show i ≠ 44 by omega]
  · simp [Head,Function.update_apply]
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafOps
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
theorem span_start (hw : Small w C) (hc : Const m) (hp : m 37 = 1) (hr : m 41 = 1) :
    Path compare w C 30 33 8 m (fun z => Frame m z 45 45 ∧ z 45 =
      lcp ((wordAt C (m 38)).drop (m 39)) ((wordAt C (m 42)).drop (m 43))) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h := DescLCE.lcp_le_left ((wordAt C (m 38)).drop (m 39)) ((wordAt C (m 42)).drop (m 43))
  rw [List.length_drop] at h
  have hlen := (hw.2 (m 38)).1
  apply Path.branch (i := 29) (r := 37) (s := 62) (yes := 31) (no := 45) (k := 31)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hp,hr,h2]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hp,hr,h2]) <;> omega
  · simp [Function.update_apply,hp,hr,h2] <;> first | omega | split <;> omega
  · decide
  apply Path.branch (i := 30) (r := 41) (s := 62) (yes := 32) (no := 45) (k := 32)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hp,hr,h2]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hp,hr,h2]) <;> omega
  · simp [Function.update_apply,hp,hr,h2] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 31) (d := 45) (op := (.lce 38 39 42 43)) (k := 33) (v := lcp ((wordAt C (m 38)).drop (m 39)) ((wordAt C (m 42)).drop (m 43)))
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hp,hr,h2] <;> omega
  · simp [Op.eval,Function.update_apply,hp,hr,h2] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 45 by omega]
  · simp [Function.update_apply]
theorem literal_start (hw : Small w C) (hc : Const m) (hp : m 37 ≤ 2) (hr : m 41 ≤ 2)
    (he : m 37 = 2 ∨ m 41 = 2) :
    Path compare w C 30 46 8 m (fun z => Frame m z 45 45 ∧ z 45 = 0) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h0 := hc.1
  by_cases h : m 37 < 2
  · apply Path.branch (i := 29) (r := 37) (s := 62) (yes := 31) (no := 45) (k := 31)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,h0]) <;> omega
    · simp [Function.update_apply,h2,h0] <;> first | omega | split <;> omega
    · decide
    apply Path.branch (i := 30) (r := 41) (s := 62) (yes := 32) (no := 45) (k := 45)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,h0]) <;> omega
    · simp [Function.update_apply,h2,h0] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 44) (d := 45) (op := (.add 60 60)) (k := 46) (v := 0)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h2,h0] <;> omega
    · simp [Op.eval,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 45 by omega]
    · simp [Function.update_apply]
  · apply Path.branch (i := 29) (r := 37) (s := 62) (yes := 31) (no := 45) (k := 45)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,h0]) <;> omega
    · simp [Function.update_apply,h2,h0] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 44) (d := 45) (op := (.add 60 60)) (k := 46) (v := 0)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h2,h0] <;> omega
    · simp [Op.eval,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 45 by omega]
    · simp [Function.update_apply]
theorem clip40 (hw : Small w C) (hc : Const m) (hp : m 40 < 2^(w-1)) (hq : m 45 < 2^(w-1)) :
    Path compare w C 33 35 5 m (fun z => Frame m z 45 45 ∧ z 45 = min (m 40) (m 45)) := by
  have hb := hw.size
  have h0 := hc.1
  by_cases h : m 40 < m 45
  · apply Path.branch (i := 32) (r := 40) (s := 45) (yes := 34) (no := 35) (k := 34)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · simp [Function.update_apply,h0] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 33) (d := 45) (op := (.add 40 60)) (k := 35) (v := m 40)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h0] <;> omega
    · simp [Op.eval,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 45 by omega]
    · simp [Function.update_apply,min_eq_left h.le]
  · apply Path.branch (i := 32) (r := 40) (s := 45) (yes := 34) (no := 35) (k := 35)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · simp [Function.update_apply,h0] <;> first | omega | split <;> omega
    · decide
    apply Path.stop
    exact ⟨fun _ _ => rfl,(min_eq_right (by omega)).symm⟩
theorem clip44 (hw : Small w C) (hc : Const m) (hp : m 44 < 2^(w-1)) (hq : m 45 < 2^(w-1)) :
    Path compare w C 35 37 5 m (fun z => Frame m z 45 45 ∧ z 45 = min (m 44) (m 45)) := by
  have hb := hw.size
  have h0 := hc.1
  by_cases h : m 44 < m 45
  · apply Path.branch (i := 34) (r := 44) (s := 45) (yes := 36) (no := 37) (k := 36)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · simp [Function.update_apply,h0] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 35) (d := 45) (op := (.add 44 60)) (k := 37) (v := m 44)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h0] <;> omega
    · simp [Op.eval,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 45 by omega]
    · simp [Function.update_apply,min_eq_left h.le]
  · apply Path.branch (i := 34) (r := 44) (s := 45) (yes := 36) (no := 37) (k := 37)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0]) <;> omega
    · simp [Function.update_apply,h0] <;> first | omega | split <;> omega
    · decide
    apply Path.stop
    exact ⟨fun _ _ => rfl,(min_eq_right (by omega)).symm⟩
theorem route_match (hw : Small w C) (hp : m 40 < 2^(w-1)) (hr : m 44 < 2^(w-1))
    (hq : m 45 = min (m 40) (m 44)) :
    Path compare w C 37 39 6 m (fun z => z = m) := by
  by_cases h : m 45 < m 40
  · apply Path.branch (i := 36) (r := 45) (s := 40) (yes := 38) (no := 39) (k := 38)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hq]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hq]) <;> omega
    · simp [Function.update_apply,hq] <;> first | omega | split <;> omega
    · decide
    apply Path.branch (i := 37) (r := 45) (s := 44) (yes := 46) (no := 39) (k := 39)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hq]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hq]) <;> omega
    · simp [Function.update_apply,hq] <;> first | omega | split <;> omega
    · decide
    apply Path.stop; rfl
  · apply Path.branch (i := 36) (r := 45) (s := 40) (yes := 38) (no := 39) (k := 39)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hq]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hq]) <;> omega
    · simp [Function.update_apply,hq] <;> first | omega | split <;> omega
    · decide
    apply Path.stop; rfl
theorem route_diff (hw : Small w C) (hp : m 40 < 2^(w-1)) (hr : m 44 < 2^(w-1))
    (hq : m 45 < min (m 40) (m 44)) :
    Path compare w C 37 46 6 m (fun z => z = m) := by
  apply Path.branch (i := 36) (r := 45) (s := 40) (yes := 38) (no := 39) (k := 38)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply]) <;> omega
  · simp [Function.update_apply] <;> first | omega | split <;> omega
  · decide
  apply Path.branch (i := 37) (r := 45) (s := 44) (yes := 46) (no := 39) (k := 46)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply]) <;> omega
  · simp [Function.update_apply] <;> first | omega | split <;> omega
  · decide
  apply Path.stop; rfl
theorem letter37 (hw : Small w C) (hc : Const m) (hh : Head m 37 s) (hg : Good w C s)
    (hq : m 45 < s.n) :
    Path compare w C 46 50 7 m (fun z => Frame m z 46 48 ∧ z 46 = ((s.word (wordAt C))[m 45]?).getD 0) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h0 := hc.1
  obtain ⟨hk,hv,ho,hn⟩ := hh
  norm_num at hv ho hn
  have ht := hg.bounds hw
  cases s with
  | span h o n =>
    simp only [tag,payload,off,Seg.n] at hk hv ho hn ht hq
    have hl : o + m 45 < (wordAt C h).length := by
      have hle : o + n ≤ (wordAt C h).length := hg.1
      omega
    have ha := (hw.2 h).2 _ (List.getElem_mem hl)
    apply Path.branch (i := 45) (r := 37) (s := 62) (yes := 47) (no := 49) (k := 47)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,hk,hv,ho]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,hk,hv,ho]) <;> omega
    · simp [Function.update_apply,h2,hk,hv,ho] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 46) (d := 48) (op := (.add 39 45)) (k := 48) (v := o + m 45)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h2,hk,hv,ho] <;> omega
    · simp [Op.eval,Function.update_apply,h2,hk,hv,ho] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.write (i := 47) (d := 46) (op := (.letter 38 48)) (k := 50) (v := ((wordAt C h)[o + m 45]?).getD 0)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h2,hk,hv,ho] <;> omega
    · simp [Op.eval,Function.update_apply,h2,hk,hv,ho] <;> first | omega | split_ifs <;> omega
    · rw [List.getElem?_eq_getElem hl];simp;omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 46 by omega,show i ≠ 48 by omega]
    · simp [Function.update_apply,Seg.word,List.getElem?_take,hq]
  | lit x =>
    simp only [tag,payload,off,Seg.n] at hk hv ho hn ht hq
    have he : m 45 = 0 := by omega
    apply Path.branch (i := 45) (r := 37) (s := 62) (yes := 47) (no := 49) (k := 49)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2,hk,hv]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2,hk,hv]) <;> omega
    · simp [Function.update_apply,h0,h2,hk,hv] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 48) (d := 46) (op := (.add 38 60)) (k := 50) (v := x)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h0,h2,hk,hv] <;> omega
    · simp [Op.eval,Function.update_apply,h0,h2,hk,hv] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 46 by omega]
    · simp [Function.update_apply,Seg.word,he]
theorem letter41 (hw : Small w C) (hc : Const m) (hh : Head m 41 s) (hg : Good w C s)
    (hq : m 45 < s.n) :
    Path compare w C 50 54 7 m (fun z => Frame m z 47 48 ∧ z 47 = ((s.word (wordAt C))[m 45]?).getD 0) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h0 := hc.1
  obtain ⟨hk,hv,ho,hn⟩ := hh
  norm_num at hv ho hn
  have ht := hg.bounds hw
  cases s with
  | span h o n =>
    simp only [tag,payload,off,Seg.n] at hk hv ho hn ht hq
    have hl : o + m 45 < (wordAt C h).length := by
      have hle : o + n ≤ (wordAt C h).length := hg.1
      omega
    have ha := (hw.2 h).2 _ (List.getElem_mem hl)
    apply Path.branch (i := 49) (r := 41) (s := 62) (yes := 51) (no := 53) (k := 51)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,hk,hv,ho]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h2,hk,hv,ho]) <;> omega
    · simp [Function.update_apply,h2,hk,hv,ho] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 50) (d := 48) (op := (.add 43 45)) (k := 52) (v := o + m 45)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h2,hk,hv,ho] <;> omega
    · simp [Op.eval,Function.update_apply,h2,hk,hv,ho] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.write (i := 51) (d := 47) (op := (.letter 42 48)) (k := 54) (v := ((wordAt C h)[o + m 45]?).getD 0)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h2,hk,hv,ho] <;> omega
    · simp [Op.eval,Function.update_apply,h2,hk,hv,ho] <;> first | omega | split_ifs <;> omega
    · rw [List.getElem?_eq_getElem hl];simp;omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 47 by omega,show i ≠ 48 by omega]
    · simp [Function.update_apply,Seg.word,List.getElem?_take,hq]
  | lit x =>
    simp only [tag,payload,off,Seg.n] at hk hv ho hn ht hq
    have he : m 45 = 0 := by omega
    apply Path.branch (i := 49) (r := 41) (s := 62) (yes := 51) (no := 53) (k := 53)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2,hk,hv]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2,hk,hv]) <;> omega
    · simp [Function.update_apply,h0,h2,hk,hv] <;> first | omega | split <;> omega
    · decide
    apply Path.write (i := 52) (d := 47) (op := (.add 42 60)) (k := 54) (v := x)
    · rfl
    · simp [Keep]
    · simp [Op.safe,Function.update_apply,h0,h2,hk,hv] <;> omega
    · simp [Op.eval,Function.update_apply,h0,h2,hk,hv] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Path.stop
    refine ⟨?_,?_⟩
    · intro i hi
      simp [Function.update_apply,show i ≠ 47 by omega]
    · simp [Function.update_apply,Seg.word,he]
theorem same_letter (hw : Small w C) (he : m 46 = m 47) (h : m 46 < 2^(w-1)) :
    Path compare w C 54 39 8 m (fun z => Frame m z 45 45 ∧ z 45 = 1) := by
  have hb := hw.size
  apply Path.branch (i := 53) (r := 47) (s := 46) (yes := 55) (no := 56) (k := 56)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,he]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,he]) <;> omega
  · simp [Function.update_apply,he] <;> first | omega | split <;> omega
  · decide
  apply Path.branch (i := 55) (r := 46) (s := 47) (yes := 57) (no := 58) (k := 58)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,he]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,he]) <;> omega
  · simp [Function.update_apply,he] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 57) (d := 45) (op := .one) (k := 39) (v := 1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,he] <;> omega
  · simp [Op.eval,Function.update_apply,he] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 45 by omega]
  · simp [Function.update_apply]
theorem lower (hw : Small w C) (hc : Const m) (he : m 47 < m 46)
    (hp : m 46 < 2^(w-1)) (hr : m 47 < 2^(w-1)) (hq : m 34 + m 45 < 2^w) :
    Path compare w C 54 62 10 m (End m (m 34 + m 45) 0) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h0 := hc.1
  apply Path.branch (i := 53) (r := 47) (s := 46) (yes := 55) (no := 56) (k := 55)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2]) <;> omega
  · simp [Function.update_apply,h0,h2] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 54) (d := 34) (op := (.add 34 45)) (k := 60) (v := m 34 + m 45)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h0,h2] <;> omega
  · simp [Op.eval,Function.update_apply,h0,h2] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 59) (d := 35) (op := (.add 60 60)) (k := 62) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h0,h2] <;> omega
  · simp [Op.eval,Function.update_apply,h0,h2] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 34 by omega,show i ≠ 35 by omega]
  · simp [Function.update_apply]
theorem higher (hw : Small w C) (hc : Const m) (he : m 46 < m 47)
    (hp : m 46 < 2^(w-1)) (hr : m 47 < 2^(w-1)) (hq : m 34 + m 45 < 2^w) :
    Path compare w C 54 62 10 m (End m (m 34 + m 45) 2) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h0 := hc.1
  apply Path.branch (i := 53) (r := 47) (s := 46) (yes := 55) (no := 56) (k := 56)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2]) <;> omega
  · simp [Function.update_apply,h0,h2] <;> first | omega | split <;> omega
  · decide
  apply Path.branch (i := 55) (r := 46) (s := 47) (yes := 57) (no := 58) (k := 57)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h2]) <;> omega
  · simp [Function.update_apply,h0,h2] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 56) (d := 34) (op := (.add 34 45)) (k := 61) (v := m 34 + m 45)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h0,h2] <;> omega
  · simp [Op.eval,Function.update_apply,h0,h2] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 60) (d := 35) (op := (.add 62 60)) (k := 62) (v := 2)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h0,h2] <;> omega
  · simp [Op.eval,Function.update_apply,h0,h2] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 34 by omega,show i ≠ 35 by omega]
  · simp [Function.update_apply]
theorem advance (hw : Small w C) (hp : m 39 + m 40 < 2^(w-1)) (hr : m 43 + m 44 < 2^(w-1))
    (h : m 34 + m 45 < 2^w) (hq : m 45 ≤ min (m 40) (m 44)) :
    Path compare w C 39 8 10 m (fun z => Frame m z 34 44 ∧ z 34 = m 34 + m 45 ∧
      z 37 = m 37 ∧ z 38 = m 38 ∧ z 39 = m 39 + m 45 ∧ z 40 = m 40 - m 45 ∧
      z 41 = m 41 ∧ z 42 = m 42 ∧ z 43 = m 43 + m 45 ∧ z 44 = m 44 - m 45) := by
  have hb := hw.size
  apply Path.write (i := 38) (d := 34) (op := (.add 34 45)) (k := 40) (v := m 34 + m 45)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 39) (d := 39) (op := (.add 39 45)) (k := 41) (v := m 39 + m 45)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 40) (d := 43) (op := (.add 43 45)) (k := 42) (v := m 43 + m 45)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 41) (d := 40) (op := (.sub 40 45)) (k := 43) (v := m 40 - m 45)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 42) (d := 44) (op := (.sub 44 45)) (k := 8) (v := m 44 - m 45)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply] <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 34 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega,show i ≠ 43 by omega,show i ≠ 44 by omega]
  · simp [Function.update_apply]
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafWords
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
abbrev val (C : Corpus) (s : Seg) := s.word (wordAt C)
def sym (C : Corpus) (s : Seg) (q : ℕ) := ((val C s)[q]?).getD 0
theorem sym_lt (hw : Small w C) (hs : Good w C s) (hq : q < s.n) : sym C s q < 2^(w-1) := by
  cases s with
  | lit x =>
    have he : q = 0 := by simp [Seg.n] at hq;omega
    simpa [sym,val,Seg.word,he] using (show x < 2^(w-1) from hs.2)
  | span h o n =>
    have he : o+n ≤ (wordAt C h).length := hs.1
    have hn : q < n := hq
    have hl : o+q < (wordAt C h).length := by omega
    simpa [sym,val,Seg.word,List.getElem?_take,hn,List.getElem?_eq_getElem hl] using
      (hw.2 h).2 _ (List.getElem_mem hl)
theorem prefix_drop (u v a b : Word) (hq : q ≤ lcp u v) :
    lcp (u++a) (v++b) = q + lcp (u.drop q ++ a) (v.drop q ++ b) ∧
    clsW (u++a) (v++b) = clsW (u.drop q ++ a) (v.drop q ++ b) := by
  induction q generalizing u v with
  | zero => simp
  | succ q ih =>
    cases u with
    | nil => simp [lcp] at hq
    | cons x u =>
      cases v with
      | nil => simp [lcp] at hq
      | cons y v =>
        rw [lcp_cons_cons] at hq
        split at hq
        · subst y
          obtain ⟨h1,h2⟩ := ih u v (by omega)
          simp only [List.cons_append,List.drop_succ_cons,lcp_cons_cons,if_true]
          constructor
          · omega
          simpa [clsW,isPreW,S2b.lexLe] using h2
        omega
theorem drop_cons (u : Word) (h : q < u.length) :
    u.drop q = (u[q]?).getD 0 :: u.drop (q+1) := by
  rw [List.getElem?_eq_getElem h]
  exact List.drop_eq_getElem_cons h
theorem mismatch (a b : Word) (hp : Good w C s) (hr : Good w C t)
    (hq : q ≤ lcp (val C s) (val C t)) (hs : q < s.n) (ht : q < t.n)
    (he : sym C s q ≠ sym C t q) :
    lcp (val C s ++ a) (val C t ++ b) = q ∧
    clsW (val C s ++ a) (val C t ++ b) = if sym C t q < sym C s q then 0 else 2 := by
  have hl : q < (val C s).length := by rw [val,Seg.word_length _ _ hp.1];exact hs
  have hl' : q < (val C t).length := by rw [val,Seg.word_length _ _ hr.1];exact ht
  obtain ⟨h1,h2⟩ := prefix_drop _ _ a b hq
  rw [h1,h2,drop_cons _ hl,drop_cons _ hl']
  unfold sym at *
  simp [lcp_cons_cons,clsW,isPreW,he,Ne.symm he,S2b.lexLe]
theorem letter_must_differ (hp : Good w C s) (hr : Good w C t)
    (hq : q = lcp (val C s) (val C t)) (hs : q < s.n) (ht : q < t.n) :
    sym C s q ≠ sym C t q := by
  have hl : q < (val C s).length := by rw [val,Seg.word_length _ _ hp.1];exact hs
  have hl' : q < (val C t).length := by rw [val,Seg.word_length _ _ hr.1];exact ht
  have h := (prefix_drop _ _ [] [] hq.le).1
  simp only [List.append_nil,drop_cons _ hl,drop_cons _ hl',lcp_cons_cons] at h
  intro he
  unfold sym at he
  rw [if_pos he] at h
  omega
theorem letter_eq (hp : Good w C s) (hr : Good w C t) (hs : 0 < s.n) (ht : 0 < t.n)
    (h : sym C s 0 = sym C t 0) : 1 ≤ lcp (val C s) (val C t) := by
  have hl : 0 < (val C s).length := by rw [val,Seg.word_length _ _ hp.1];exact hs
  have hl' : 0 < (val C t).length := by rw [val,Seg.word_length _ _ hr.1];exact ht
  by_contra hn
  exact letter_must_differ hp hr (by omega) hs ht h
def remainder (s : Seg) (D : Desc) (q : ℕ) : Desc :=
  if q < s.n then s.rest q :: D else D
theorem spell_remainder (hp : Good w C s) (D : Desc) (q : ℕ) :
    spell C (remainder s D q) = (val C s).drop q ++ spell C D := by
  unfold remainder
  split
  · rename_i h
    rw [spell,Desc.word_cons,Seg.word_rest_valid _ _ hp.1 _ h]
  · rename_i h
    have he : (val C s).length ≤ q := by rw [val,Seg.word_length _ _ hp.1];omega
    simp [List.drop_eq_nil_of_le he]
theorem length_remainder (s : Seg) (D : Desc) (q : ℕ) :
    (remainder s D q).length = D.length + if q < s.n then 1 else 0 := by
  unfold remainder;split <;> simp
theorem Good.rest (hg : Good w C s) (hq : q < s.n) : Good w C (s.rest q) := by
  refine ⟨Seg.Valid.rest _ _ hg.1 _ hq.le,?_⟩
  cases s <;> exact hg.2
theorem Head.rest (hh : Head m r s) (hq : q < s.n)
    (hk : z r = m r) (hv : z (r+1) = m (r+1)) (ho : z (r+2) = m (r+2) + q)
    (hn : z (r+3) = m (r+3) - q) : Head z r (s.rest q) := by
  unfold Head
  rw [hk,hv,ho,hn,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
  cases s with
  | span _ _ _ => exact ⟨rfl,rfl,rfl,rfl⟩
  | lit a =>
    have : q = 0 := by simp [Seg.n] at hq;omega
    simp [this,Seg.rest]
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafBlock
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
def Holds (m : Mem) (q : ℕ) (z : Mem) := Frame m z 45 48 ∧ z 45 = q
theorem clip (hw : Small w C) (hc : Const m) (hp : Head m 37 s) (hr : Head m 41 t)
    (hs : Good w C s) (ht : Good w C t) (h1 : tag s = 1) (h2 : tag t = 1) :
    Path compare w C 30 37 18 m (Holds m (lcp (val C s) (val C t))) := by
  have hsb := hs.bounds hw
  have htb := ht.bounds hw
  have hm : m 40 = s.n := hp.2.2.2
  have hn : m 44 = t.n := hr.2.2.2
  apply (span_start hw hc (hp.1.trans h1) (hr.1.trans h2)).bind (t := 10) le_rfl
  rintro y ⟨f,hq⟩
  have he : y 45 < 2^(w-1) := by
    rw [hq]
    apply lt_of_le_of_lt (DescLCE.lcp_le_left _ _)
    rw [List.length_drop]
    exact lt_of_le_of_lt (Nat.sub_le ..) (hw.2 _).1
  have hy := f 40 (by decide)
  apply (clip40 hw (f.const (by decide) hc) (by omega) he).bind (t := 5) le_rfl
  rintro u ⟨g,hu⟩
  have fg := f.trans g
  have hx := fg 44 (by decide)
  apply (clip44 hw (fg.const (by decide) hc) (by omega) (by omega)).map le_rfl
  rintro v ⟨k,hv⟩
  refine ⟨(fg.trans k).sub (by decide) (by decide),?_⟩
  rw [hv,hx,hu,hy,hm,hn,hq]
  have p1 : m 38 = payload s := hp.2.1
  have p2 : m 39 = off s := hp.2.2.1
  have r1 : m 42 = payload t := hr.2.1
  have r2 : m 43 = off t := hr.2.2.1
  rw [p1,p2,r1,r2]
  cases s <;> cases t <;> simp [tag] at h1 h2
  simp [val,Seg.word,DescLCE.lcp_take_take,off,payload,Seg.n,min_comm,min_left_comm,min_assoc]
def AdvancePath (w : ℕ) (C : Corpus) (m : Mem) (s t : Seg) :=
  min s.n t.n ≤ lcp (val C s) (val C t) ∧
  Path compare w C 30 39 48 m (Holds m (min s.n t.n))
theorem dispatch (hw : Small w C) (hc : Const m) (hp : Head m 37 s) (hr : Head m 41 t)
    (hs : Good w C s) (ht : Good w C t) (hs0 : 0 < s.n) (ht0 : 0 < t.n) :
    AdvancePath w C m s t ∨
      ∃ q, q < s.n ∧ q < t.n ∧ q ≤ lcp (val C s) (val C t) ∧
        (q = lcp (val C s) (val C t) ∨ q = 0 ∧ min s.n t.n = 1) ∧
        Path compare w C 30 46 24 m (Holds m q) := by
  have hsb := hs.bounds hw
  have htb := ht.bounds hw
  have hm : m 40 = s.n := hp.2.2.2
  have hn : m 44 = t.n := hr.2.2.2
  by_cases h : tag s = 1 ∧ tag t = 1
  · have hclip := clip hw hc hp hr hs ht h.1 h.2
    rcases lt_or_ge (lcp (val C s) (val C t)) (min s.n t.n) with hlt|hge
    · right
      refine ⟨_,lt_of_lt_of_le hlt (min_le_left ..),lt_of_lt_of_le hlt (min_le_right ..),le_rfl,
        Or.inl rfl,?_⟩
      apply hclip.bind (t := 6) le_rfl
      rintro y ⟨f,hy⟩
      have h40 := f 40 (by decide)
      have h44 := f 44 (by decide)
      apply (route_diff hw (by omega : y 40 < _) (by omega) (by omega)).map le_rfl
      rintro z rfl
      exact ⟨f,hy⟩
    left
    refine ⟨hge,?_⟩
    have hl := DescLCE.lcp_le_left (val C s) (val C t)
    have hr' := DescLCE.lcp_le_right (val C s) (val C t)
    rw [val,Seg.word_length _ _ hs.1] at hl
    rw [show (val C t).length = t.n from Seg.word_length _ _ ht.1] at hr'
    change lcp (val C s) (val C t) ≤ s.n at hl
    apply hclip.bind (t := 6) (by decide)
    rintro y ⟨f,hy⟩
    have h40 := f 40 (by decide)
    have h44 := f 44 (by decide)
    apply (route_match hw (by omega : y 40 < _) (by omega) (by omega)).map le_rfl
    rintro z rfl
    exact ⟨f,by omega⟩
  right
  have hm1 : min s.n t.n = 1 := by
    cases s <;> cases t <;> simp [tag,Seg.n] at h hs0 ht0 ⊢ <;> omega
  refine ⟨0,hs0,ht0,Nat.zero_le _,Or.inr ⟨rfl,hm1⟩,?_⟩
  have hp1 := hp.1
  have hr1 := hr.1
  apply (literal_start hw hc (by omega) (by omega) (by omega)).map (by decide)
  rintro y ⟨f,hf⟩
  exact ⟨f.sub le_rfl (by decide),hf⟩
theorem probes (hw : Small w C) (hc : Const m) (hp : Head m 37 s) (hr : Head m 41 t)
    (hs : Good w C s) (ht : Good w C t) (hs0 : q < s.n) (ht0 : q < t.n)
    (hstart : Path compare w C 30 46 24 m (Holds m q)) :
    Path compare w C 30 54 38 m (fun z =>
      Holds m q z ∧ z 46 = sym C s q ∧ z 47 = sym C t q) := by
  apply hstart.bind (t := 14) le_rfl
  rintro y ⟨f,hy⟩
  apply (letter37 hw (f.const (by decide) hc) (f.head (by decide) hp) hs (by omega)).bind (t := 7) le_rfl
  rintro u ⟨g,hu⟩
  have fg := f.trans (g.sub (by decide) le_rfl)
  have gu := g 45 (by decide)
  apply (letter41 hw (fg.const (by decide) hc) (fg.head (by decide) hr) ht (by omega)).map le_rfl
  rintro v ⟨k,hv⟩
  refine ⟨⟨fg.trans (k.sub (by decide) le_rfl),by rw [k 45 (by decide),gu,hy]⟩,?_,?_⟩
  · rw [k 46 (by decide),hu,hy];rfl
  · rw [hv,gu,hy];rfl
def Finished (C : Corpus) (m : Mem) (D E : Desc) :=
  End m (m 34 + lcp (spell C D) (spell C E)) (clsW (spell C D) (spell C E))
theorem compare_heads (hw : Small w C) (hc : Const m) (hp : Head m 37 s) (hr : Head m 41 t)
    (hs : Good w C s) (ht : Good w C t) (hs0 : 0 < s.n) (ht0 : 0 < t.n)
    (hsize : m 34 + s.n < 2^w) (D E : Desc) :
    AdvancePath w C m s t ∨ Path compare w C 30 62 48 m (Finished C m (s::D) (t::E)) := by
  rcases dispatch hw hc hp hr hs ht hs0 ht0 with h|⟨q,hsq,htq,hq,hmode,hstart⟩
  · exact Or.inl h
  have pp := probes hw hc hp hr hs ht hsq htq hstart
  have ha := sym_lt hw hs hsq
  have hb := sym_lt hw ht htq
  by_cases he : sym C s q = sym C t q
  · left
    rcases hmode with hk|⟨rfl,hk⟩
    · exact False.elim (letter_must_differ hs ht hk hsq htq he)
    refine ⟨by rw [hk];exact letter_eq hs ht hs0 ht0 he,?_⟩
    apply pp.bind (t := 8) (by decide)
    rintro y ⟨⟨f,hy⟩,hp',hr'⟩
    apply (same_letter hw (by omega : y 46 = y 47) (by omega)).map le_rfl
    rintro z ⟨g,hz⟩
    exact ⟨f.trans (g.sub le_rfl (by decide)),hz.trans hk.symm⟩
  right
  obtain ⟨hl,hc'⟩ := mismatch (spell C D) (spell C E) hs ht hq hsq htq he
  unfold Finished
  change Path compare w C 30 62 48 m (End m (m 34 + lcp (val C s ++ spell C D) (val C t ++ spell C E))
    (clsW (val C s ++ spell C D) (val C t ++ spell C E)))
  rw [hl,hc']
  apply pp.bind (t := 10) le_rfl
  rintro y ⟨⟨f,hy⟩,hp',hr'⟩
  have h34 := f 34 (by decide)
  split
  · apply (lower hw (f.const (by decide) hc) (by omega) (by omega) (by omega) (by omega)).map le_rfl
    rintro z ⟨g,hz,hc⟩
    exact ⟨(f.sub (by decide) (by decide)).trans g,by omega,hc⟩
  · apply (higher hw (f.const (by decide) hc) (by omega) (by omega) (by omega) (by omega)).map le_rfl
    rintro z ⟨g,hz,hc⟩
    exact ⟨(f.sub (by decide) (by decide)).trans g,by omega,hc⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafCursor
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
def Cursor (w : ℕ) (C : Corpus) (m : Mem) (r p : ℕ) (D : Desc) : Prop :=
  if m (r+3) = 0 then Tape w C m (m p) D
  else ∃ s T, D = s::T ∧ Head m r s ∧ Good w C s ∧ Tape w C m (m p) T
theorem Cursor.active (h : Cursor w C m r p D) (ha : 0 < m (r+3)) :
    ∃ s T, D = s::T ∧ Head m r s ∧ Good w C s ∧ Tape w C m (m p) T := by
  rwa [Cursor,if_neg ha.ne'] at h
theorem Cursor.idle (h : Cursor w C m r p D) (ha : m (r+3) = 0) :
    Tape w C m (m p) D := by rwa [Cursor,if_pos ha] at h
theorem Cursor.frame (h : Cursor w C m r p D) (f : ∀ i ≥ 128, z i = m i)
    (hp : z p = m p) (hr : ∀ i, r ≤ i → i ≤ r+3 → z i = m i) :
    Cursor w C z r p D := by
  unfold Cursor at *
  rw [hp,hr _ (by omega) le_rfl]
  split at h
  · rename_i hz
    rw [if_pos hz]
    exact h.frame f
  · rename_i hz
    rw [if_neg hz]
    obtain ⟨s,T,rfl,hh,hg,ht⟩ := h
    refine ⟨s,T,rfl,?_,hg,ht.frame f⟩
    unfold Head
    rw [hr _ le_rfl (by omega),hr _ (by omega) (by omega),hr _ (by omega) (by omega),
      hr _ (by omega) le_rfl]
    exact hh
def skip (s : Seg) (D : Desc) := if s.n = 0 then D else s::D
theorem loaded (h : Tape w C m (m p) (s::D)) (f : ∀ i ≥ 128, z i = m i)
    (hp : z p = m p+4) (hh : Head z r s) :
    Cursor w C z r p (skip s D) ∧ spell C (skip s D) = spell C (s::D) := by
  obtain ⟨_,_,_,_,_,hg,ht⟩ := h
  have hz : Tape w C z (z p) D := hp.symm ▸ ht.frame f
  unfold Cursor skip
  rw [hh.2.2.2]
  by_cases h0 : s.n = 0
  · rw [if_pos h0,if_pos h0]
    exact ⟨hz,by rw [spell,spell,Desc.word_cons,Seg.word_empty _ _ hg.1 h0,List.nil_append]⟩
  rw [if_neg h0,if_neg h0]
  exact ⟨⟨s,D,rfl,hh,hg,hz⟩,rfl⟩
theorem moved (ht : Tape w C m (m p) D) (hh : Head m r s) (hg : Good w C s)
    (f : ∀ i ≥ 128, z i = m i) (hp : z p = m p)
    (hk : z r = m r) (hv : z (r+1) = m (r+1)) (ho : z (r+2) = m (r+2) + q)
    (hn : z (r+3) = m (r+3) - q) :
    Cursor w C z r p (remainder s D q) := by
  have hz : Tape w C z (z p) D := by rw [hp];exact ht.frame f
  unfold Cursor remainder
  by_cases hq : q < s.n
  · rw [if_pos hq,if_neg (by rw [hn,hh.2.2.2];omega)]
    exact ⟨_,_,rfl,hh.rest hq hk hv ho hn,hg.rest hq,hz⟩
  rw [if_neg hq,if_pos (by rw [hn,hh.2.2.2];omega)]
  exact hz
def Work (m : Mem) (D E : Desc) := 96*(D.length+E.length)+
  (if m 40 = 0 then 26 else 0)+(if m 44 = 0 then 26 else 0)+16
theorem Work.loadP (h : m 40 = 0) (h40 : z 40 = s.n) (h44 : z 44 = m 44) :
    22 + Work z (skip s D) E < Work m (s::D) E := by
  unfold Work skip
  rw [h,h40,h44]
  simp only [List.length_cons]
  split_ifs <;> (try simp only [List.length_cons]) <;> omega
theorem Work.loadR (h : m 44 = 0) (h44 : z 44 = s.n) (h40 : z 40 = m 40) :
    3 + (22 + Work z D (skip s E)) < Work m D (s::E) := by
  unfold Work skip
  rw [h,h44,h40]
  simp only [List.length_cons]
  split_ifs <;> (try simp only [List.length_cons]) <;> omega
theorem Work.consume (hs : m 40 = s.n) (ht : m 44 = t.n) (hq : q = min s.n t.n)
    (h40 : z 40 = m 40 - q) (h44 : z 44 = m 44 - q) :
    64 + Work z (remainder s D q) (remainder t E q) < Work m (s::D) (t::E) := by
  unfold Work
  rw [length_remainder,length_remainder,h40,h44,hs,ht]
  simp only [List.length_cons]
  rcases le_total s.n t.n with h|h
  · rw [min_eq_left h] at hq
    subst q
    by_cases he : s.n = t.n
    · rw [he];simp;omega
    have hl : s.n < t.n := by omega
    simp [hl,show t.n - s.n ≠ 0 by omega];omega
  · rw [min_eq_right h] at hq
    subst q
    by_cases he : s.n = t.n
    · rw [he];simp;omega
    have hl : t.n < s.n := by omega
    simp [hl,show s.n - t.n ≠ 0 by omega];omega
theorem Finished.frame (h : Finished C z D E m) {u : Mem}
    (hf : Frame u z 32 63) (he : z 34 = u 34) :
    Finished C u D E m :=
  ⟨hf.trans h.1,by rw [h.2.1,he],h.2.2⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafWalk
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
def Solves (w : ℕ) (C : Corpus) (n : ℕ) := ∀ (m : Mem) (D E : Desc) (i : ℕ),
  (i = 8 ∨ i = 19 ∧ 0 < m 40) →
  Const m → Cursor w C m 37 32 D → Cursor w C m 41 33 E →
  m 34 + (spell C D).length < 2^w →
  Work m D E ≤ n → Path compare w C i 62 n m (Finished C m D E)
variable {n : ℕ}
theorem result_skip {u : Mem} {D' E' : Desc} (h : Finished C z D' E' u)
    (hf : Frame m z 32 63) (he : z 34 = m 34)
    (hd : spell C D' = spell C D) (hr : spell C E' = spell C E) :
    Finished C m D E u := by
  have hh := h.frame hf he
  unfold Finished at *
  rwa [hd,hr] at hh
theorem consume (hw : Small w C) (hc : Const m) (hp : Head m 37 s) (hr : Head m 41 t)
    (hs : Good w C s) (ht : Good w C t)
    (hD : Tape w C m (m 32) D) (hE : Tape w C m (m 33) E)
    (hsize : m 34 + (spell C (s::D)).length < 2^w) (hwork : Work m (s::D) (t::E) ≤ n)
    (ih : ∀ k < n, Solves w C k) (hadv : AdvancePath w C m s t) :
    Path compare w C 30 62 (n-6) m (Finished C m (s::D) (t::E)) := by
  let q := min s.n t.n
  have hp40 : m 40 = s.n := hp.2.2.2
  have hr44 : m 44 = t.n := hr.2.2.2
  have hp39 : m 39 = off s := hp.2.2.1
  have hr43 : m 43 = off t := hr.2.2.1
  have hs' := hs.bounds hw
  have ht' := ht.bounds hw
  have hn : 64 ≤ n := by unfold Work at hwork;simp only [List.length_cons] at hwork;omega
  apply hadv.2.bind (t := n-54) (by omega)
  rintro y ⟨f,hy⟩
  have h39 := f 39 (by decide)
  have h40 := f 40 (by decide)
  have h43 := f 43 (by decide)
  have h44 := f 44 (by decide)
  have h34 := f 34 (by decide)
  have hlen : (spell C (s::D)).length = s.n + (spell C D).length := by
    rw [spell,Desc.word_cons,List.length_append,Seg.word_length _ _ hs.1]
  apply (advance hw (by omega : y 39 + y 40 < _) (by omega) (by omega) (by omega)).bind
    (t := n-64) (by omega)
  rintro z ⟨g,hz,h37,h38,h39',h40',h41,h42,h43',h44'⟩
  have fg := (f.sub (by decide : 32 ≤ 45) (by decide : 48 ≤ 63)).trans
    (g.sub (by decide) (by decide))
  have hheap : ∀ i ≥ 128, z i = m i := fun i hi => fg i (by omega)
  have h32 : z 32 = m 32 := (g 32 (by decide)).trans (f 32 (by decide))
  have h33 : z 33 = m 33 := (g 33 (by decide)).trans (f 33 (by decide))
  have h40'' : z 40 = m 40 - q := by unfold q;omega
  have h44'' : z 44 = m 44 - q := by unfold q;omega
  have hP := moved hD hp hs hheap h32 (h37.trans (f _ (by decide))) (h38.trans (f _ (by decide)))
    (by change z 39 = m 39 + q;unfold q;omega) h40''
  have hR := moved hE hr ht hheap h33 (h41.trans (f _ (by decide))) (h42.trans (f _ (by decide)))
    (by change z 43 = m 43 + q;unfold q;omega) h44''
  have hbudget := Work.consume (D := D) (E := E) hp40 hr44 (show q = min s.n t.n from rfl) h40'' h44''
  have hlen' : z 34 + (spell C (remainder s D q)).length < 2^w := by
    rw [spell_remainder hs,List.length_append,List.length_drop,val,Seg.word_length _ _ hs.1]
    unfold q;omega
  apply (ih (n-64) (by omega) z _ _ 8 (Or.inl rfl) (g.const (by decide) (f.const (by decide) hc))
    hP hR hlen' (by omega)).map le_rfl
  rintro u ⟨gu,hu,hc'⟩
  have hstep := prefix_drop _ _ (spell C D) (spell C E) hadv.1
  rw [spell_remainder hs,spell_remainder ht] at hu hc'
  refine ⟨fg.trans gu,?_,?_⟩
  · change u 34 = m 34 + lcp (val C s ++ spell C D) (val C t ++ spell C E)
    rw [hstep.1];unfold q at hu;omega
  · exact hc'.trans hstep.2.symm
theorem solves (hw : Small w C) (n : ℕ) : Solves w C n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m D E i hi hc hD hE hsize hwork
    have hb : 16 ≤ n := by unfold Work at hwork;omega
    by_cases hz : m 40 = 0
    · have he : i = 8 := by omega
      subst i
      have hd := hD.idle hz
      cases D with
      | nil =>
        apply (emptyP hw hc hz hd).map (by omega)
        intro z h
        simpa [Finished,spell,Desc.word_nil,lcp_nil_left,clsW,isPreW] using h
      | cons s D =>
        have hn : 22 ≤ n := by unfold Work at hwork;simp only [List.length_cons] at hwork;omega
        apply (refillP hw hc hz hd).bind (t := n-22) (by omega)
        rintro z ⟨f,hp,hh⟩
        have hf : Frame m z 32 63 := fun i hi => f i (by omega) (by omega)
        have hk : ∀ j ≥ 128, z j = m j := fun j hj => hf j (by omega)
        obtain ⟨hP,he⟩ := loaded hd hk hp hh
        have hR := hE.frame hk (f 33 (by decide) (by decide)) (fun j hj hj' => f j (by omega) (by omega))
        have hc' : Const z := by
          unfold Const
          rw [f 60 (by decide) (by decide),f 61 (by decide) (by decide),
            f 62 (by decide) (by decide),f 63 (by decide) (by decide)]
          exact hc
        have h34 := f 34 (by decide) (by decide)
        have hb' := Work.loadP (D := D) (E := E) hz (show z 40 = s.n from hh.2.2.2) (f 44 (by decide) (by decide))
        apply (ih (n-22) (by omega) z _ _ 8 (Or.inl rfl) hc' hP hR
          (by rw [h34,he];exact hsize) (by omega)).map le_rfl
        exact fun _ h => result_skip h hf h34 he rfl
    obtain ⟨s,D,rfl,hp,hs,hd⟩ := hD.active (by change 0 < m 40;omega)
    have hs' := hs.bounds hw
    have h40 : m 40 = s.n := hp.2.2.2
    have hv : Path compare w C i 19 3 m (fun z => z = m) := by
      rcases hi with rfl|⟨rfl,_⟩
      · exact activeP hw hc (by omega) (by omega)
      apply Path.stop;rfl
    apply hv.bind (t := n-3) (by omega)
    intro u hu;subst u
    by_cases hz' : m 44 = 0
    · have hr := hE.idle hz'
      cases E with
      | nil =>
        apply (emptyR hw hc hz' hr).map (by omega)
        intro z h
        have hn : (spell C (s::D)).length > 0 := by
          rw [spell,Desc.word_cons,List.length_append,Seg.word_length _ _ hs.1];omega
        unfold Finished
        cases he : spell C (s::D) with
        | nil => simp [he] at hn
        | cons a as => simpa [spell,Desc.word_nil,clsW,isPreW,S2b.lexLe,lcp_nil_right] using h
      | cons t E =>
        have hn : 25 ≤ n := by unfold Work at hwork;simp only [List.length_cons] at hwork;omega
        apply (refillR hw hc hz' hr).bind (t := n-25) (by omega)
        rintro z ⟨f,hp',hh⟩
        have hf : Frame m z 32 63 := fun i hi => f i (by omega) (by omega)
        have hk : ∀ j ≥ 128, z j = m j := fun j hj => hf j (by omega)
        obtain ⟨hR,he⟩ := loaded hr hk hp' hh
        have hP := hD.frame hk (f 32 (by decide) (by decide)) (fun j hj hj' => f j (by omega) (by omega))
        have hc' : Const z := by
          unfold Const
          rw [f 60 (by decide) (by decide),f 61 (by decide) (by decide),
            f 62 (by decide) (by decide),f 63 (by decide) (by decide)]
          exact hc
        have h34 := f 34 (by decide) (by decide)
        have h40' := f 40 (by decide) (by decide)
        have hb' := Work.loadR (D := s::D) (E := E) hz' (show z 44 = t.n from hh.2.2.2) h40'
        apply (ih (n-25) (by omega) z _ _ 19 (Or.inr ⟨rfl,by omega⟩) hc' hP hR
          (by rw [h34];exact hsize) (by omega)).map le_rfl
        exact fun _ h => result_skip h hf h34 rfl he
    obtain ⟨t,E,rfl,hr,ht,he⟩ := hE.active (by change 0 < m 44;omega)
    have ht' := ht.bounds hw
    have h44 : m 44 = t.n := hr.2.2.2
    apply (activeR hw hc (by omega : 0 < m 44) (by omega)).bind (t := n-6) (by omega)
    intro u hu;subst u
    have hl : m 34 + s.n < 2^w := by
      rw [spell,Desc.word_cons,List.length_append,Seg.word_length _ _ hs.1] at hsize;omega
    rcases compare_heads hw hc hp hr hs ht (by omega) (by omega) hl D E with h|h
    · exact consume hw hc hp hr hs ht hd he hsize hwork ih h
    apply h.map _ (fun _ h => h)
    unfold Work at hwork;simp only [List.length_cons] at hwork;omega
theorem comparator (hw : Small w C) (hp : Tape w C m (m 32) D) (hr : Tape w C m (m 33) E)
    (hlen : (spell C D).length < 2^w) :
    Path compare w C 1 62 (96*(D.length+E.length)+82) m
      (End m (lcp (spell C D) (spell C E)) (clsW (spell C D) (spell C E))) := by
  apply (init hw m).bind (t := 96*(D.length+E.length)+68) (by omega)
  rintro z ⟨f,hc,h34,h40,h44⟩
  have hP : Cursor w C z 37 32 D := by
    unfold Cursor;rw [if_pos h40,f 32 (by decide)];exact hp.frame (fun i hi => f i (by omega))
  have hR : Cursor w C z 41 33 E := by
    unfold Cursor;rw [if_pos h44,f 33 (by decide)];exact hr.frame (fun i hi => f i (by omega))
  apply (solves hw (96*(D.length+E.length)+68) z D E 8 (Or.inl rfl) hc hP hR (by omega)
    (by unfold Work;rw [h40,h44];simp)).map le_rfl
  rintro u ⟨g,hu,hc⟩
  exact ⟨(f.sub (by decide) le_rfl).trans g,by omega,hc⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafCmp
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
def cmpGraph : Graph := compare ++ [.set 60 (.sub 32 32) 0]
def cmpCode (b exit : ℕ) := program cmpGraph b exit
theorem Path.extend {g : Graph} {Q : Mem → Prop} {n : ℕ} (h : Path g w C i j n m Q)
    (extra : Graph) : Path (g ++ extra) w C i j n m Q := by
  intro P a ha
  apply h P a
  intro k op hk
  apply ha k op
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).choose]
  exact hk
theorem cmp_path (hw : Small w C) (hp : Tape w C m (m 32) D) (hr : Tape w C m (m 33) E)
    (hlen : (spell C D).length < 2^w) :
    Path cmpGraph w C 1 0 (96*(D.length+E.length)+84) m
      (End m (lcp (spell C D) (spell C E)) (clsW (spell C D) (spell C E))) := by
  apply ((comparator hw hp hr hlen).extend [.set 60 (.sub 32 32) 0]).bind (t := 2) (by omega)
  rintro z ⟨f,hq,hc⟩
  apply Path.write (i := 61) (d := 60) (op := .sub 32 32) (k := 0) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe]
  · simp [Op.eval]
  · positivity
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro j hj
    rw [Function.update_of_ne (by omega),f j hj]
  · simp [Function.update_apply,hq,hc]
variable {P : OracleProgram} {x : Config w} {b exit : ℕ}
theorem cmp_run (hw : Small w C) (hP : placed P b (cmpCode b exit)) (hx : x.pc = b)
    (hp : Tape w C (regs x) (regs x 32) D) (hr : Tape w C (regs x) (regs x 33) E)
    (hlen : (spell C D).length < 2^w) :
    ∃ y, Sends P C Keep x y (96*(D.length+E.length)+84) [] ∧ y.pc = exit ∧
      (∀ i, i < 32 ∨ 63 < i → i ≠ 127 → y.mem i = x.mem i) ∧
      regs y 34 = lcp (spell C D) (spell C E) ∧ regs y 35 = clsW (spell C D) (spell C E) := by
  obtain ⟨y,z,hy,py,hz,f,hq,hc⟩ := cmp_path hw hp hr hlen P _ (layout _ _ _ _ hP)
    (x := x) (by simpa [addr] using hx) (fun _ _ => rfl)
  refine ⟨y,hy,py,?_,(hz 34 (by decide)).trans hq,(hz 35 (by decide)).trans hc⟩
  intro i hi hi'
  exact BitVec.eq_of_toNat_eq ((hz i hi').trans (f i hi))
theorem Tape.valid (h : Tape w C m p D) : D.Valid (wordAt C) := by
  induction D generalizing p with
  | nil => exact Desc.valid_nil _
  | cons s D ih =>
    obtain ⟨_,_,_,_,_,hs,ht⟩ := h
    exact (Desc.valid_cons _ _ _).mpr ⟨hs.1,ih ht⟩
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

-- LeafTable
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
def Input (w : ℕ) (C : Corpus) (m : Mem) (D : Desc) (T : Rows) :=
  Tape w C m (m 17) D ∧ Vector w C m (m 18) T
def Reg (m : Mem) (a b c : ℕ) :=
  m 1 = a ∧ m 2 = b ∧ m 3 = c ∧ m 5 = 0 ∧ m 6 = 1 ∧ m 7 = 2
def Stays (m z : Mem) := z 9 = m 9 ∧ ∀ i, Keep i → z i = m i
def Pivot (m : Mem) (a b c mid : ℕ) (z : Mem) :=
  Stays m z ∧ Reg z a b c ∧ z 4 = mid ∧ z 32 = m 17 ∧ z 33 = m (m 18+mid+1)
def EndSearch (m : Mem) (c x : ℕ) (z : Mem) :=
  Stays m z ∧ z 1 = x ∧ z 3 = c ∧ z 5 = 0 ∧ z 6 = 1 ∧ z 7 = 2
def Test (C : Corpus) (D : Desc) (T : Rows) (c i : ℕ) := (PCls (wordAt C) D T c i).1
def rate (d h : ℕ) := 96*(d+h)+106
def searchBudget (d h rows : ℕ) := rate d h * (Nat.log 2 rows + 1) + 3
def leafBudget (d h rows : ℕ) := 2 * searchBudget d h rows + 29
def searchSlots : Graph := [
 .lt 3 35 63 64, .set 2 (.add 4 5) 65, .set 1 (.add 4 6) 65,
 .lt 1 2 66 74,
 .set 4 (.sub 2 1) 67, .set 4 (.div 4 7) 68, .set 4 (.add 1 4) 69,
 .set 8 (.add 18 4) 70, .set 8 (.add 8 6) 71, .set 33 (.load 8) 72,
 .set 32 (.add 17 5) 1, .set 5 (.add 5 5) 1,
 .lt 3 6 75 79,
 .set 9 (.add 1 5) 76, .set 3 .one 77,
 .set 1 (.add 5 5) 78, .set 2 (.load 18) 65,
 .set 10 (.sub 1 9) 0,
 .set 5 (.sub 17 17) 81, .set 6 .one 82, .set 7 (.add 6 6) 83,
 .set 3 (.add 5 5) 77 ]
def search : Graph := compare ++ searchSlots
def leafCode (b exit : ℕ) : OracleProgram :=
  .word (.jmp (addr (b+1) exit 80)) :: program search (b+1) exit
variable {T : Rows} {a b c : ℕ}
theorem Vector.frame (h : Vector w C m p T) (f : ∀ i ≥ 128, z i = m i) : Vector w C z p T := by
  obtain ⟨hp,hl,hm,ht⟩ := h
  refine ⟨hp,hl,(f _ hp).trans hm,?_⟩
  intro i hi
  rw [f _ (by omega)]
  exact (ht _ hi).frame f
theorem Vector.valid (h : Vector w C m p T) : ∀ r ∈ T, r.2.Valid (wordAt C) := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  simpa [rowDesc,List.getElem?_eq_getElem hi] using (h.2.2.2 i hi).valid
theorem Input.frame (h : Input w C m D T) (f : ∀ i, Keep i → z i = m i) : Input w C z D T := by
  unfold Input
  rw [f 17 (by simp [Keep]),f 18 (by simp [Keep])]
  exact ⟨h.1.frame (fun i hi => f i (Or.inr hi)),h.2.frame (fun i hi => f i (Or.inr hi))⟩
theorem Stays.trans {u : Mem} (h : Stays m z) (h' : Stays z u) : Stays m u :=
  ⟨h'.1.trans h.1,fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem Input.ptr (h : Input w C m D T) (hi : i < T.length) :
    m 17 < 2^(w-1) ∧ m (m 18+i+1) < 2^(w-1) :=
  ⟨h.1.bounds.2,(h.2.2.2.2 i hi).bounds.2⟩
theorem class_bound (p r : Word) : clsW p r ≤ 2 := by
  unfold clsW;split_ifs <;> decide
theorem reg_id (h : Reg m a b c) (hf : Frame m z 32 63) : Reg z a b c := by
  unfold Reg
  rw [hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),hf 5 (by decide),hf 6 (by decide),hf 7 (by decide)]
  exact h
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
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
theorem log_run (c : Corpus) (code : At P b (logLoop b)) (hw : 1 ≤ w)
    (pc : x.pc=b) (pos : 0<n) (small : n+2<2^(w-1))
    (fit : s+Nat.log 2 n < 2^w) (num : (x.mem 40).toNat=n) (counter : (x.mem 63).toNat=s)
    (two : (x.mem 62).toNat=2) (one : (x.mem 44).toNat=1) :
    ∃ y, Cost P c x y (5*Nat.log 2 n+2) ∧ y.pc=b+5 ∧ (y.mem 63).toNat=s+Nat.log 2 n ∧
      ∀ j, (j=44 ∨ j=45 ∨ j=53 ∨ j=58 ∨ j=59 ∨ 128≤j) → y.mem j=x.mem j := by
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

-- SlotRegs
section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w s m p r : ℕ} {P : OracleProgram} {x : Config w}
def logSetup : OracleProgram := [
  .word (.add 62 44 44),
  .word (.add 63 44 45)]
theorem logSetup_run (c : Corpus) (code : At P x.pc logSetup)
    (fit : 2 < 2^w)
    (r44 : (x.mem 44).toNat=1)
    (r45 : (x.mem 45).toNat=0)
    : ∃ y, Cost P c x y 2 ∧ y.pc=x.pc+2 ∧
      (y.mem 62).toNat=2 ∧
      (y.mem 63).toNat=1 ∧
      ∀ i, i≠62 → i≠63 → y.mem i=x.mem i := by
  have pc1 : P[x.pc]?=some (.word (.add 62 44 44)) := by
    exact code.hd
  obtain ⟨x1,e1,g1⟩ := add c (n:=2) pc1 (by rw [r44] <;> omega) (by omega)
  have pc2 : P[x1.pc]?=some (.word (.add 63 44 45)) := by
    rw [g1.pc]
    exact code.tail.hd
  obtain ⟨x2,e2,g2⟩ := add c (n:=1) pc2 (by rw [g1.same 44 (by decide), r44, g1.same 45 (by decide), r45] <;> omega) (by omega)
  refine ⟨_, ((e1.cost g1.inp).seq (e2.cost g2.inp)), ?_, ?_, ?_, ?_⟩
  · rw [g2.pc, g1.pc]
  · rw [g2.same 62 (by decide), g1.val]
  · rw [g2.val]
  · intro i h62 h63
    rw [g2.same _ h63, g1.same _ h62]
def slotSetup : OracleProgram := [
  .word (.add 60 53 45),
  .word (.add 61 58 45),
  .word (.add 55 63 63),
  .word (.add 55 55 55),
  .word (.add 55 55 55),
  .word (.add 55 55 55),
  .word (.add 55 55 55),
  .word (.add 58 44 44),
  .word (.add 58 58 58),
  .word (.add 58 58 44),
  .word (.add 46 59 58),
  .word (.add 46 46 55),
  .word (.add 58 58 58),
  .word (.add 58 58 44),
  .word (.add 58 58 44),
  .word (.add 58 58 44),
  .word (.add 58 58 55),
  .word (.add 55 55 44),
  .word (.add 53 46 55)]
theorem slotSetup_run (c : Corpus) (code : At P x.pc slotSetup)
    (upper : p+6+64*r<2^w) (low : 128≤p) (src : s<2^w) (root : m<2^w)
    (r44 : (x.mem 44).toNat=1)
    (r45 : (x.mem 45).toNat=0)
    (r53 : (x.mem 53).toNat=s)
    (r58 : (x.mem 58).toNat=m)
    (r59 : (x.mem 59).toNat=p)
    (r63 : (x.mem 63).toNat=r)
    : ∃ y, Cost P c x y 19 ∧ y.pc=x.pc+19 ∧
      (y.mem 60).toNat=s ∧
      (y.mem 61).toNat=m ∧
      (y.mem 46).toNat=p+5+32*r ∧
      (y.mem 58).toNat=32*r+13 ∧
      (y.mem 55).toNat=32*r+1 ∧
      (y.mem 53).toNat=p+5+32*r+(32*r+1) ∧
      ∀ i, i≠60 → i≠61 → i≠55 → i≠58 → i≠46 → i≠53 → y.mem i=x.mem i := by
  have pc1 : P[x.pc]?=some (.word (.add 60 53 45)) := by
    exact code.hd
  obtain ⟨x1,e1,g1⟩ := add c (n:=s) pc1 (by rw [r53, r45] <;> omega) (by omega)
  have pc2 : P[x1.pc]?=some (.word (.add 61 58 45)) := by
    rw [g1.pc]
    exact code.tail.hd
  obtain ⟨x2,e2,g2⟩ := add c (n:=m) pc2 (by rw [g1.same 58 (by decide), r58, g1.same 45 (by decide), r45] <;> omega) (by omega)
  have pc3 : P[x2.pc]?=some (.word (.add 55 63 63)) := by
    rw [g2.pc, g1.pc]
    exact code.tail.tail.hd
  obtain ⟨x3,e3,g3⟩ := add c (n:=2*r) pc3 (by rw [g2.same 63 (by decide), g1.same 63 (by decide), r63] <;> omega) (by omega)
  have pc4 : P[x3.pc]?=some (.word (.add 55 55 55)) := by
    rw [g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.hd
  obtain ⟨x4,e4,g4⟩ := add c (n:=4*r) pc4 (by rw [g3.val] <;> omega) (by omega)
  have pc5 : P[x4.pc]?=some (.word (.add 55 55 55)) := by
    rw [g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.hd
  obtain ⟨x5,e5,g5⟩ := add c (n:=8*r) pc5 (by rw [g4.val] <;> omega) (by omega)
  have pc6 : P[x5.pc]?=some (.word (.add 55 55 55)) := by
    rw [g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.hd
  obtain ⟨x6,e6,g6⟩ := add c (n:=16*r) pc6 (by rw [g5.val] <;> omega) (by omega)
  have pc7 : P[x6.pc]?=some (.word (.add 55 55 55)) := by
    rw [g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x7,e7,g7⟩ := add c (n:=32*r) pc7 (by rw [g6.val] <;> omega) (by omega)
  have pc8 : P[x7.pc]?=some (.word (.add 58 44 44)) := by
    rw [g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x8,e8,g8⟩ := add c (n:=2) pc8 (by rw [g7.same 44 (by decide), g6.same 44 (by decide), g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc9 : P[x8.pc]?=some (.word (.add 58 58 58)) := by
    rw [g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x9,e9,g9⟩ := add c (n:=4) pc9 (by rw [g8.val] <;> omega) (by omega)
  have pc10 : P[x9.pc]?=some (.word (.add 58 58 44)) := by
    rw [g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x10,e10,g10⟩ := add c (n:=5) pc10 (by rw [g9.val, g9.same 44 (by decide), g8.same 44 (by decide), g7.same 44 (by decide), g6.same 44 (by decide), g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc11 : P[x10.pc]?=some (.word (.add 46 59 58)) := by
    rw [g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x11,e11,g11⟩ := add c (n:=p+5) pc11 (by rw [g10.same 59 (by decide), g9.same 59 (by decide), g8.same 59 (by decide), g7.same 59 (by decide), g6.same 59 (by decide), g5.same 59 (by decide), g4.same 59 (by decide), g3.same 59 (by decide), g2.same 59 (by decide), g1.same 59 (by decide), r59, g10.val] <;> omega) (by omega)
  have pc12 : P[x11.pc]?=some (.word (.add 46 46 55)) := by
    rw [g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x12,e12,g12⟩ := add c (n:=p+5+32*r) pc12 (by rw [g11.val, g11.same 55 (by decide), g10.same 55 (by decide), g9.same 55 (by decide), g8.same 55 (by decide), g7.val] <;> omega) (by omega)
  have pc13 : P[x12.pc]?=some (.word (.add 58 58 58)) := by
    rw [g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x13,e13,g13⟩ := add c (n:=10) pc13 (by rw [g12.same 58 (by decide), g11.same 58 (by decide), g10.val] <;> omega) (by omega)
  have pc14 : P[x13.pc]?=some (.word (.add 58 58 44)) := by
    rw [g13.pc, g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x14,e14,g14⟩ := add c (n:=11) pc14 (by rw [g13.val, g13.same 44 (by decide), g12.same 44 (by decide), g11.same 44 (by decide), g10.same 44 (by decide), g9.same 44 (by decide), g8.same 44 (by decide), g7.same 44 (by decide), g6.same 44 (by decide), g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc15 : P[x14.pc]?=some (.word (.add 58 58 44)) := by
    rw [g14.pc, g13.pc, g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x15,e15,g15⟩ := add c (n:=12) pc15 (by rw [g14.val, g14.same 44 (by decide), g13.same 44 (by decide), g12.same 44 (by decide), g11.same 44 (by decide), g10.same 44 (by decide), g9.same 44 (by decide), g8.same 44 (by decide), g7.same 44 (by decide), g6.same 44 (by decide), g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc16 : P[x15.pc]?=some (.word (.add 58 58 44)) := by
    rw [g15.pc, g14.pc, g13.pc, g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x16,e16,g16⟩ := add c (n:=13) pc16 (by rw [g15.val, g15.same 44 (by decide), g14.same 44 (by decide), g13.same 44 (by decide), g12.same 44 (by decide), g11.same 44 (by decide), g10.same 44 (by decide), g9.same 44 (by decide), g8.same 44 (by decide), g7.same 44 (by decide), g6.same 44 (by decide), g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc17 : P[x16.pc]?=some (.word (.add 58 58 55)) := by
    rw [g16.pc, g15.pc, g14.pc, g13.pc, g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x17,e17,g17⟩ := add c (n:=32*r+13) pc17 (by rw [g16.val, g16.same 55 (by decide), g15.same 55 (by decide), g14.same 55 (by decide), g13.same 55 (by decide), g12.same 55 (by decide), g11.same 55 (by decide), g10.same 55 (by decide), g9.same 55 (by decide), g8.same 55 (by decide), g7.val] <;> omega) (by omega)
  have pc18 : P[x17.pc]?=some (.word (.add 55 55 44)) := by
    rw [g17.pc, g16.pc, g15.pc, g14.pc, g13.pc, g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x18,e18,g18⟩ := add c (n:=32*r+1) pc18 (by rw [g17.same 55 (by decide), g16.same 55 (by decide), g15.same 55 (by decide), g14.same 55 (by decide), g13.same 55 (by decide), g12.same 55 (by decide), g11.same 55 (by decide), g10.same 55 (by decide), g9.same 55 (by decide), g8.same 55 (by decide), g7.val, g17.same 44 (by decide), g16.same 44 (by decide), g15.same 44 (by decide), g14.same 44 (by decide), g13.same 44 (by decide), g12.same 44 (by decide), g11.same 44 (by decide), g10.same 44 (by decide), g9.same 44 (by decide), g8.same 44 (by decide), g7.same 44 (by decide), g6.same 44 (by decide), g5.same 44 (by decide), g4.same 44 (by decide), g3.same 44 (by decide), g2.same 44 (by decide), g1.same 44 (by decide), r44] <;> omega) (by omega)
  have pc19 : P[x18.pc]?=some (.word (.add 53 46 55)) := by
    rw [g18.pc, g17.pc, g16.pc, g15.pc, g14.pc, g13.pc, g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
    exact code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨x19,e19,g19⟩ := add c (n:=p+5+32*r+(32*r+1)) pc19 (by rw [g18.same 46 (by decide), g17.same 46 (by decide), g16.same 46 (by decide), g15.same 46 (by decide), g14.same 46 (by decide), g13.same 46 (by decide), g12.val, g18.val] <;> omega) (by omega)
  refine ⟨_, (((((((((((((((((((e1.cost g1.inp).seq (e2.cost g2.inp)).seq (e3.cost g3.inp)).seq (e4.cost g4.inp)).seq (e5.cost g5.inp)).seq (e6.cost g6.inp)).seq (e7.cost g7.inp)).seq (e8.cost g8.inp)).seq (e9.cost g9.inp)).seq (e10.cost g10.inp)).seq (e11.cost g11.inp)).seq (e12.cost g12.inp)).seq (e13.cost g13.inp)).seq (e14.cost g14.inp)).seq (e15.cost g15.inp)).seq (e16.cost g16.inp)).seq (e17.cost g17.inp)).seq (e18.cost g18.inp)).seq (e19.cost g19.inp)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g19.pc, g18.pc, g17.pc, g16.pc, g15.pc, g14.pc, g13.pc, g12.pc, g11.pc, g10.pc, g9.pc, g8.pc, g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
  · rw [g19.same 60 (by decide), g18.same 60 (by decide), g17.same 60 (by decide), g16.same 60 (by decide), g15.same 60 (by decide), g14.same 60 (by decide), g13.same 60 (by decide), g12.same 60 (by decide), g11.same 60 (by decide), g10.same 60 (by decide), g9.same 60 (by decide), g8.same 60 (by decide), g7.same 60 (by decide), g6.same 60 (by decide), g5.same 60 (by decide), g4.same 60 (by decide), g3.same 60 (by decide), g2.same 60 (by decide), g1.val]
  · rw [g19.same 61 (by decide), g18.same 61 (by decide), g17.same 61 (by decide), g16.same 61 (by decide), g15.same 61 (by decide), g14.same 61 (by decide), g13.same 61 (by decide), g12.same 61 (by decide), g11.same 61 (by decide), g10.same 61 (by decide), g9.same 61 (by decide), g8.same 61 (by decide), g7.same 61 (by decide), g6.same 61 (by decide), g5.same 61 (by decide), g4.same 61 (by decide), g3.same 61 (by decide), g2.val]
  · rw [g19.same 46 (by decide), g18.same 46 (by decide), g17.same 46 (by decide), g16.same 46 (by decide), g15.same 46 (by decide), g14.same 46 (by decide), g13.same 46 (by decide), g12.val]
  · rw [g19.same 58 (by decide), g18.same 58 (by decide), g17.val]
  · rw [g19.same 55 (by decide), g18.val]
  · rw [g19.val]
  · intro i h60 h61 h55 h58 h46 h53
    rw [g19.same _ h53, g18.same _ h55, g17.same _ h58, g16.same _ h58, g15.same _ h58, g14.same _ h58, g13.same _ h58, g12.same _ h46, g11.same _ h46, g10.same _ h58, g9.same _ h58, g8.same _ h58, g7.same _ h55, g6.same _ h55, g5.same _ h55, g4.same _ h55, g3.same _ h55, g2.same _ h61, g1.same _ h60]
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
structure VectorOut (x y : Config w) (d p n exit : ℕ) : Prop where
  pc : y.pc=exit
  inp : y.input=x.input
  dest : (y.mem 46).toNat=d+n
  data : ∀ i,i<n → (y.mem (d+i)).toNat=p+6*i
  keep : ∀ j,j≠46 → j≠53 → j≠55 → (j<d ∨ d+n≤j) → y.mem j=x.mem j
theorem vector_run (c : Corpus) (n : ℕ) (code : At P b (vector b exit))
    (hw : 1≤w) (max : 1<2^(w-1)) (small : n<2^(w-1)) (low : 128≤d)
    (hi : d+n<2^w) (fit : p+6*n<2^w)
    (pc : x.pc=b) (count : (x.mem 55).toNat=n) (one : (x.mem 44).toNat=1)
    (dest : (x.mem 46).toNat=d) (src : (x.mem 53).toNat=p) (six : (x.mem 58).toNat=6) :
    ∃ y, Span P c x y (6*n+2) ∧ VectorOut x y d p n exit := by
  induction n generalizing x d p with
  | zero =>
    have head : At P x.pc (guard 55 44 exit) := by rw [pc];exact code.left
    obtain ⟨y,e,py,iy,fy⟩ := stop c head hw count one max
    exact ⟨y,e,py,iy,by rw [fy _ (by decide),dest,Nat.add_zero],by simp,fun j _ _ ne _ => fy j ne⟩
  | succ n ih =>
    have head : At P x.pc (guard 55 44 exit) := by rw [pc];exact code.left
    obtain ⟨u,e1,pc1,in1,left,f1⟩ := more c head count one small
    have body : At P u.pc (emit 46 44 [53] ++ [.word (.add 53 53 58),.word (.jmp b)]) := by
      rw [pc1,pc];exact code.right
    obtain ⟨v,e2,g⟩ := emit_run c body.left low (by simp;omega) (by decide) (by decide)
      (by decide) (by simp) (by rw [f1 _ (by decide),dest]) (by rw [f1 _ (by decide),one])
    have step : P[v.pc]?=some (.word (.add 53 53 58)) := by rw [g.pc];exact body.right.hd
    have fix (r : ℕ) (a : r≠46) (b : r≠55) (s : r<d ∨ d+1≤r) : v.mem r=x.mem r :=
      (g.keep r a s).trans (f1 r b)
    obtain ⟨t,e3,h⟩ := add c (n:=p+6) step (by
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
    obtain ⟨y,e5,r⟩ := ih (x:=q) (p:=p+6) (d:=d+1) (by omega) (by omega) (by omega)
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
        rw [show d+i.succ=d+1+i by omega,r.data i (by omega)];omega
    · intro j a b z sep
      exact (r.keep j a b z (by omega)).trans (keep j a b z (by omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Begin
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w b d p n : ℕ} {P : OracleProgram} {x : Config w}
def beginCode : OracleProgram := emit 46 44 [51] ++
  [.word (.add 53 50 52),.word (.add 55 51 45),.word (.add 58 52 52),.word (.add 58 58 52)]
structure Started (x y : Config w) (d p n : ℕ) : Prop where
  pc : y.pc=x.pc+6
  inp : y.input=x.input
  dest : (y.mem 46).toNat=d+1
  size : (y.mem d).toNat=n
  src : (y.mem 53).toNat=p+1
  count : (y.mem 55).toNat=n
  six : (y.mem 58).toNat=6
  keep : ∀ j,j≠46 → j≠53 → j≠55 → j≠58 → j≠d → y.mem j=x.mem j
theorem begin_run (c : Corpus) (code : At P x.pc beginCode) (low : 128≤d)
    (hi : d+1<2^w) (pos : 1≤p) (fit : p+1<2^w)
    (unit : (x.mem 44).toNat=1) (zero : (x.mem 45).toNat=0)
    (dest : (x.mem 46).toNat=d) (before : (x.mem 50).toNat=p-1)
    (count : (x.mem 51).toNat=n) (two : (x.mem 52).toNat=2) :
    ∃ y, Span P c x y 6 ∧ Started x y d p n := by
  obtain ⟨u,e,g⟩ := emit_run c code.left low hi (by decide) (by decide)
    (by decide) (by simp) dest unit
  have f (j : ℕ) (a : j≠46) (s : j≠d) : u.mem j=x.mem j := g.keep j a
    (by simp;omega)
  have h1 : P[u.pc]?=some (.word (.add 53 50 52)) := by rw [g.pc]; exact code.right.hd
  obtain ⟨v,e1,g1⟩ := add c (n:=p+1) h1 (by
    rw [f _ (by decide) (by omega),f _ (by decide) (by omega),before,two];omega) fit
  have h2 : P[v.pc]?=some (.word (.add 55 51 45)) := by rw [g1.pc,g.pc];exact code.right.tail.hd
  obtain ⟨s,e2,g2⟩ := add c (n:=n) h2 (by
    rw [g1.same _ (by decide),g1.same _ (by decide),f _ (by decide) (by omega),
      f _ (by decide) (by omega),count,zero,Nat.add_zero]) (by rw [←count];exact (x.mem 51).isLt)
  have h3 : P[s.pc]?=some (.word (.add 58 52 52)) := by
    rw [g2.pc,g1.pc,g.pc];exact code.right.tail.tail.hd
  have t : (s.mem 52).toNat=2 := by
    rw [g2.same _ (by decide),g1.same _ (by decide),f _ (by decide) (by omega),two]
  obtain ⟨z,e3,g3⟩ := add c (n:=4) h3 (by rw [t]) (by omega)
  have h4 : P[z.pc]?=some (.word (.add 58 58 52)) := by
    rw [g3.pc,g2.pc,g1.pc,g.pc];exact code.right.tail.tail.tail.hd
  obtain ⟨y,e4,g4⟩ := add c (n:=6) h4 (by rw [g3.val,g3.same _ (by decide),t]) (by omega)
  have keep (j : ℕ) (a : j≠53) (b : j≠55) (d : j≠58) : y.mem j=u.mem j := by
    rw [g4.same _ d,g3.same _ d,g2.same _ b,g1.same _ a]
  have h : (u.mem d).toNat=(x.mem 51).toNat := g.data 0 (by simp)
  refine ⟨y,(((e.seq e1).seq e2).seq e3).seq e4,?_,?_,?_,?_,?_,?_,g4.val,?_⟩
  · rw [g4.pc,g3.pc,g2.pc,g1.pc,g.pc];rfl
  · rw [g4.inp,g3.inp,g2.inp,g1.inp,g.inp]
  · rw [keep _ (by decide) (by decide) (by decide),g.endPtr];rfl
  · rw [keep _ (by omega) (by omega) (by omega),h,count]
  · rw [g4.same _ (by decide),g3.same _ (by decide),g2.same _ (by decide),g1.val]
  · rw [g4.same _ (by decide),g3.same _ (by decide),g2.val]
  · exact fun j a b z q r => (keep j b z q).trans (f _ a r)
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Tape
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf ErrataCosts
variable {w N a k exit : ℕ} {c : Corpus} {db : Dictionary} {edit : Bool} {x : Config w}
theorem Table.entry {m : ℕ → BitVec w} {d : ℕ} (t : Table c m d db)
    (i : ℕ) (hi : i<db.length) :
    Cells m (d+6*i) (record c db[i].1 db[i].2) := by
  induction db generalizing d i with
  | nil => simp at hi
  | cons r rs ih =>
    rcases r with ⟨id,h⟩
    cases i with
    | zero => exact t.1
    | succ i =>
      rw [List.getElem_cons_succ,show d+6*(i+1)=d+6+6*i by omega]
      exact ih t.2 i (by simpa using hi)
theorem small_corpus (hN : 2≤N) (valid : Valid N a c db)
    (wide : 5*Nat.clog 2 (N+a+3) ≤ w) : Small w c := by
  obtain ⟨hw,cap⟩ := fit hN wide
  have half := (quarters hw).2
  constructor
  · by_contra! bad
    have ub : 2^(w-1) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  intro i
  refine ⟨(wordAt_length_le valid i).trans_lt (by omega),?_⟩
  intro v hv
  by_cases hi : i<c.size
  · simp only [wordAt,Array.getElem?_eq_getElem hi,Option.getD_some] at hv
    exact (valid.2.2.1 (getElem c i hi) (by simp) v hv).trans_lt (by omega)
  · simp [wordAt,Array.getElem?_eq_none (by omega : c.size ≤ i)] at hv
theorem Initial.tape (r : Initial N k edit c db exit x) (hN : 2≤N)
    (valid : Valid N a c db) (wide : 5*Nat.clog 2 (N+a+3) ≤ w)
    (i : ℕ) (hi : i<db.length) :
    (x.mem (base w+6*i)).toNat=db[i].1 ∧
    Tape w c (regs x) (base w+6*i+1) (raw c db[i].2) := by
  obtain ⟨hw,cap⟩ := fit hN wide
  have half := (quarters hw).2
  have sz := valid.1
  have handle := (valid.2.2.2.2.2 _ (List.getElem_mem hi)).2
  have f := r.rows.entry i hi
  have room := r.room
  exact ⟨f 0 (by simp [record]),by omega,f 1 (by simp [record]),f 2 (by simp [record]),
    f 3 (by simp [record]),f 4 (by simp [record]),⟨by simp [Seg.Valid],by change db[i].2<_ ; omega⟩,
    by omega,by omega,f 5 (by simp [record])⟩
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
def stage (b exit : ℕ) := beginCode ++ vector (b+6) exit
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
theorem stage_run (code : At P b (stage b exit)) (hN : 2≤N)
    (valid : Valid N a c db) (wide : 5*Nat.clog 2 (N+a+3) ≤ w)
    (g : Initial N k edit c db b x) :
    ∃ y, Span P c x y (6*db.length+8) ∧ Staged N k edit c db exit y := by
  have hw := (fit hN wide).1
  obtain ⟨full,half⟩ := quarters hw
  have cap := capacity hN wide
  have sz := valid.2.2.2.1
  let d := metadata w db.length
  have de : d=base w+6*db.length := rfl
  have here : At P x.pc beginCode := by rw [g.pc];exact code.left
  obtain ⟨u,e1,r⟩ := begin_run c (d:=d) (p:=base w) here (by omega) (by omega)
    (by omega) (by omega) g.unit g.zero g.stop g.before g.count g.two
  have unit : (u.mem 44).toNat=1 := by
    rw [r.keep _ (by decide) (by decide) (by decide) (by decide) (by omega),g.unit]
  obtain ⟨y,e2,v⟩ := vector_run c db.length (b:=b+6) (exit:=exit) (d:=d+1) (p:=base w+1)
    code.right (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [r.pc,g.pc]) r.count unit r.dest r.src r.six
  have keep (j : ℕ) (l : j<46 ∨ j=51 ∨ 58<j) (s : j<d ∨ d+1+db.length≤j) : y.mem j=x.mem j :=
    (v.keep j (by omega) (by omega) (by omega) (by omega)).trans
      (r.keep j (by omega) (by omega) (by omega) (by omega) (by omega))
  rw [show 6*db.length+8=6+(6*db.length+2) by omega]
  refine ⟨y,e1.seq e2,v.pc,v.inp.trans (r.inp.trans g.inp),e2.out.trans (e1.out.trans g.out),
    ?_,?_,?_,?_,?_,v.dest,?_,by change d+1+db.length<_ ; omega,small_corpus hN valid wide,
    ?_,v.data,?_,?_⟩
  · rw [keep _ (by decide) (by omega),g.Nval]
  · rw [keep _ (by decide) (by omega),g.kval]
  · rw [keep _ (by decide) (by omega),g.mode]
  · rw [keep _ (by decide) (by omega),g.unit]
  · rw [keep _ (by decide) (by omega),g.zero]
  · rw [keep _ (by decide) (by omega),g.count]
  · change (y.mem d).toNat=_
    rw [v.keep _ (by omega) (by omega) (by omega) (by omega),r.size]
  · intro i hi
    obtain ⟨id,t⟩ := g.tape hN valid wide i hi
    refine ⟨(congrArg BitVec.toNat (keep _ (by omega) (by omega))).trans id,?_⟩
    unfold raw at t ⊢
    simp only [Tape,regs] at t ⊢
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),keep _ (by omega) (by omega),
      keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact t
  · intro j lo sep
    change j<base w ∨ d+1+db.length≤j at sep
    exact (keep _ (by omega) (by omega)).trans (g.blank j lo (by omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Pack
section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w s d b exit F : ℕ} {x : Config w} {P : OracleProgram}
def Indexed (F : ℕ) (m : ℕ → BitVec w) (s : ℕ) (ids : List ℕ) :=
  ∀ i,(hi : i < ids.length) → ∃ p,F≤p ∧ (m (s+i)).toNat=p+1 ∧ (m p).toNat=ids[i]
def pack (b exit : ℕ) : OracleProgram :=
  guard 55 44 exit ++ (copyID ++ [.word (.jmp b)])
structure Packed (x y : Config w) (s d : ℕ) (ids : List ℕ) (exit : ℕ) : Prop where
  pc : y.pc=exit
  inp : y.input=x.input
  src : (y.mem 53).toNat=s+ids.length
  dest : (y.mem 54).toNat=d+ids.length
  data : Cells y.mem d ids
  keep : ∀ j,(j<53 ∨ 57<j) → (j<d ∨ d+ids.length≤j) → y.mem j=x.mem j
theorem pack_run (c : Corpus) (ids : List ℕ) (code : At P b (pack b exit))
    (hw : 1≤w) (max : 1<2^(w-1)) (small : ids.length<2^(w-1))
    (low : 128≤d) (hi : d+ids.length≤ F) (start : F ≤ s) (fit : s+ids.length<2^w)
    (pc : x.pc=b) (count : (x.mem 55).toNat=ids.length) (unit : (x.mem 44).toNat=1)
    (dest : (x.mem 54).toNat=d) (src : (x.mem 53).toNat=s) (rows : Indexed F x.mem s ids) :
    ∃ y, Span P c x y (9*ids.length+2) ∧ Packed x y s d ids exit := by
  induction ids generalizing x d s with
  | nil =>
    have head : At P x.pc (guard 55 44 exit) := by rw [pc];exact code.left
    obtain ⟨y,e,py,iy,fy⟩ := stop c head hw count unit max
    exact ⟨y,e,py,iy,by rw [fy _ (by decide),src];rfl,by rw [fy _ (by decide),dest];rfl,
      by simp [Cells],fun j reg _ => fy j (by omega)⟩
  | cons id ids ih =>
    rw [List.length_cons] at small hi fit count ⊢
    have head : At P x.pc (guard 55 44 exit) := by rw [pc];exact code.left
    obtain ⟨u,e1,pc1,in1,left,f1⟩ := more c head count unit small
    have body : At P u.pc (copyID ++ [.word (.jmp b)]) := by rw [pc1,pc];exact code.right
    obtain ⟨p,p0,ptr,val⟩ := rows 0 (by simp)
    rw [Nat.add_zero] at ptr
    obtain ⟨v,e2,g⟩ := copyID_run c (d:=d) (s:=s) (id:=id) (p:=p) body.left
      (by rw [f1 _ (by decide),dest]) (by rw [f1 _ (by decide),src])
      (by rw [f1 _ (by decide),unit]) (by rw [f1 _ (by omega),ptr])
      (by rw [f1 _ (by omega)];exact val) low (by omega) (by omega) (by omega)
    have last : P[v.pc]?=some (.word (.jmp b)) := by rw [g.pc];exact body.right.hd
    let q := {v with pc:=b}
    have e3 : Span P c v q 1 := jump c last
    have keep (j : ℕ) (reg : j<53 ∨ 57<j) (sep : j≠d) : q.mem j=x.mem j :=
      (g.keep j (by omega) sep).trans (f1 j (by omega))
    have ready : (q.mem 55).toNat=ids.length := by
      change (v.mem 55).toNat=_
      rw [g.keep _ (by decide) (by omega),left]
    have tail : Indexed F q.mem (s+1) ids := by
      intro i ii
      obtain ⟨a,lo,at',val'⟩ := rows (i+1) (by simp [ii])
      refine ⟨a,lo,?_,?_⟩
      · rw [keep _ (by omega) (by omega),Nat.add_assoc, Nat.add_comm 1];exact at'
      · rw [keep _ (by omega) (by omega)];exact val'
    obtain ⟨y,e4,r⟩ := ih (x:=q) (d:=d+1) (s:=s+1) (by omega) (by omega)
      (by omega) (by omega) (by omega) rfl ready (by rw [keep _ (by decide) (by omega),unit])
      g.dest g.src tail
    rw [show 9*(ids.length+1)+2=2+6+1+(9*ids.length+2) by omega]
    refine ⟨y,((e1.seq e2).seq e3).seq e4,r.pc,r.inp.trans (g.inp.trans in1),
      by rw [r.src,List.length_cons];omega,by rw [r.dest,List.length_cons];omega,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,r.keep _ (by omega) (.inl (by omega))]
        exact g.data
      | succ i =>
        rw [show d+i.succ=d+1+i by omega]
        exact r.data i (by simpa using hi)
    · intro j reg sep
      rw [List.length_cons] at sep
      exact (r.keep _ reg (by omega)).trans (keep _ reg (by omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Address
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w : ℕ} {x : Config w} {P : OracleProgram}
def lowAddr : OracleProgram := [.word (.add 54 44 44),
  .word (.add 54 54 54),
  .word (.add 54 54 54),
  .word (.add 54 54 54),
  .word (.add 54 54 54),
  .word (.add 54 54 54),
  .word (.add 54 54 54)]
theorem lowAddr_run (c : Corpus) (code : At P x.pc lowAddr) (one : (x.mem 44).toNat=1)
    (hw : 128<2^w) :
    ∃ y,Span P c x y 7 ∧ y.pc=x.pc+7 ∧ y.input=x.input ∧ (y.mem 54).toNat=128 ∧
      ∀ j,j≠54 → y.mem j=x.mem j := by
  have h1 : P[x.pc]?=some (.word (.add 54 44 44)) := by exact code.hd
  obtain ⟨s1,e1,g1⟩ := add c (n:=2) h1 (by rw [one]) (by omega)
  have h2 : P[s1.pc]?=some (.word (.add 54 54 54)) := by rw [g1.pc];exact code.tail.hd
  obtain ⟨s2,e2,g2⟩ := add c (n:=4) h2 (by rw [g1.val]) (by omega)
  have h3 : P[s2.pc]?=some (.word (.add 54 54 54)) := by rw [g2.pc, g1.pc];exact code.tail.tail.hd
  obtain ⟨s3,e3,g3⟩ := add c (n:=8) h3 (by rw [g2.val]) (by omega)
  have h4 : P[s3.pc]?=some (.word (.add 54 54 54)) := by rw [g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.hd
  obtain ⟨s4,e4,g4⟩ := add c (n:=16) h4 (by rw [g3.val]) (by omega)
  have h5 : P[s4.pc]?=some (.word (.add 54 54 54)) := by rw [g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.hd
  obtain ⟨s5,e5,g5⟩ := add c (n:=32) h5 (by rw [g4.val]) (by omega)
  have h6 : P[s5.pc]?=some (.word (.add 54 54 54)) := by rw [g5.pc, g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.tail.hd
  obtain ⟨s6,e6,g6⟩ := add c (n:=64) h6 (by rw [g5.val]) (by omega)
  have h7 : P[s6.pc]?=some (.word (.add 54 54 54)) := by rw [g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc];exact code.tail.tail.tail.tail.tail.tail.hd
  obtain ⟨s7,e7,g7⟩ := add c (n:=128) h7 (by rw [g6.val]) (by omega)
  refine ⟨s7,((((((e1.seq e2).seq e3).seq e4).seq e5).seq e6).seq e7),?_,?_,g7.val,?_⟩
  · rw [g7.pc, g6.pc, g5.pc, g4.pc, g3.pc, g2.pc, g1.pc]
  · rw [g7.inp, g6.inp, g5.inp, g4.inp, g3.inp, g2.inp, g1.inp]
  · intro j ne
    rw [g7.same j ne, g6.same j ne, g5.same j ne, g4.same j ne, g3.same j ne, g2.same j ne, g1.same j ne]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- Publish
section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
variable {w s b exit F root stack : ℕ} {x : Config w} {P : OracleProgram}
def publishHead : OracleProgram := lowAddr ++ ([.word (.load 55 53),.word (.add 53 53 44)] ++ emit 54 44 [55])
def publish (b : ℕ) := publishHead ++ (pack (b+11) (b+20) ++ emit 54 44 [58,59])
structure Published (x y : Config w) (ids : List ℕ) (root stack : ℕ) : Prop where
  pc : y.pc=x.pc+24
  inp : y.input=x.input
  labels : terminalTable y=ids
  rootPtr : (y.mem (129+ids.length)).toNat=root
  stackPtr : (y.mem (130+ids.length)).toNat=stack
  keep : ∀ j,(j<53 ∨ 57<j) → (j<128 ∨ 131+ids.length≤j) → y.mem j=x.mem j
theorem labels_eq (ids : List ℕ) (count : (x.mem 128).toNat=ids.length)
    (data : Cells x.mem 129 ids) : terminalTable x=ids := by
  unfold terminalTable
  rw [count]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  exact data i hj
theorem publish_run (c : Corpus) (ids : List ℕ) (code : At P x.pc (publish x.pc))
    (hw : 1≤w) (max : 1<2^(w-1)) (small : ids.length<2^(w-1))
    (hi : 131+ids.length≤ F) (start : F ≤ s) (fit : s+1+ids.length<2^w)
    (unit : (x.mem 44).toNat=1) (src : (x.mem 53).toNat=s)
    (rp : (x.mem 58).toNat=root) (sp : (x.mem 59).toNat=stack)
    (count : (x.mem s).toNat=ids.length) (rows : Indexed F x.mem (s+1) ids) :
    ∃ y, Span P c x y (9*ids.length+17) ∧ Published x y ids root stack := by
  obtain ⟨u,e1,p1,i1,d1,f1⟩ := lowAddr_run c code.left.left unit (by omega)
  have h : At P u.pc ([.word (.load 55 53),.word (.add 53 53 44)] ++ emit 54 44 [55]) := by
    rw [p1];exact code.left.right
  obtain ⟨v,e2,g2⟩ := load c (n:=ids.length) (p:=s) h.left.hd
    (by rw [f1 _ (by decide),src]) (by rw [f1 _ (by omega),count])
  have next : P[v.pc]?=some (.word (.add 53 53 44)) := by rw [g2.pc];exact h.left.tail.hd
  obtain ⟨t,e3,g3⟩ := add c (n:=s+1) next (by
    rw [g2.same _ (by decide),g2.same _ (by decide),f1 _ (by decide),f1 _ (by decide),src,unit])
    (by omega)
  have body : At P t.pc (emit 54 44 [55]) := by rw [g3.pc,g2.pc];exact h.right
  obtain ⟨z,e4,g4⟩ := emit_run c (d:=128) body (by decide) (by simp;omega)
    (by decide) (by decide) (by decide) (by simp) (by rw [g3.same _ (by decide),g2.same _ (by decide),d1])
    (by rw [g3.same _ (by decide),g2.same _ (by decide),f1 _ (by decide),unit])
  have keep (j : ℕ) (reg : j<53 ∨ 55<j) (n : j≠128) : z.mem j=x.mem j := by
    rw [g4.keep _ (by omega) (by simp;omega),g3.same _ (by omega),g2.same _ (by omega),f1 _ (by omega)]
  have zr : Indexed F z.mem (s+1) ids := by
    intro i hi'
    obtain ⟨p,a,j,v⟩ := rows i hi'
    refine ⟨p,a,?_,?_⟩
    · rw [keep _ (by omega) (by omega),j]
    · rw [keep _ (by omega) (by omega),v]
  have size : (z.mem 128).toNat=(t.mem 55).toNat := g4.data 0 (by simp)
  rw [g3.same _ (by decide),g2.val] at size
  obtain ⟨q,e5,p⟩ := pack_run c ids (b:=x.pc+11) (exit:=x.pc+20) (s:=s+1) (d:=129)
    code.right.left hw max small (by decide) (by omega) (by omega) fit
    (by rw [g4.pc,g3.pc,g2.pc,p1];rfl)
    (by rw [g4.keep _ (by decide) (.inl (by decide)),g3.same _ (by decide),g2.val])
    (by rw [keep _ (by decide) (by decide),unit]) g4.endPtr
    (by rw [g4.keep _ (by decide) (.inl (by decide)),g3.val]) zr
  have regs (j : ℕ) (reg : j<53 ∨ 57<j) (l : j<128) : q.mem j=x.mem j :=
    (p.keep _ reg (.inl (by omega))).trans (keep _ (by omega) (by omega))
  have tail : At P q.pc (emit 54 44 [58,59]) := by rw [p.pc];exact code.right.right
  obtain ⟨y,e6,r⟩ := emit_run c tail (d:=129+ids.length) (by omega) (by simp;omega)
    (by decide) (by decide) (by decide) (by simp) p.dest (by rw [regs _ (by decide) (by decide),unit])
  rw [show 9*ids.length+17=7+1+1+2+(9*ids.length+2)+4 by omega]
  refine ⟨y,((((e1.seq e2).seq e3).seq e4).seq e5).seq e6,?_,?_,?_,?_,?_,?_⟩
  · rw [r.pc,p.pc];rfl
  · rw [r.inp,p.inp,g4.inp,g3.inp,g2.inp,i1]
  · apply labels_eq
    · rw [r.keep _ (by decide) (.inl (by omega)),p.keep _ (by decide) (.inl (by decide)),size]
    · intro i hi'
      rw [r.keep _ (by omega) (.inl (by omega))]
      exact p.data i hi'
  · have v : (y.mem (129+ids.length)).toNat=(q.mem 58).toNat := r.data 0 (by simp)
    rw [v,regs _ (by decide) (by decide),rp]
  · have v : (y.mem (129+ids.length+1)).toNat=(q.mem 59).toNat := r.data 1 (by simp)
    rw [show 130+ids.length=129+ids.length+1 by omega,v,regs _ (by decide) (by decide),sp]
  · intro j reg sep
    rw [r.keep _ (by omega) (by simp;omega),p.keep _ reg (by omega),keep _ (by omega) (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- HourLayout
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem locate_decomp (tabs : Tables) (labels : List ℕ) (h : labels ∈ tabs) :
    ∃ pre post : List ℕ, tabs.flatten = pre ++ labels ++ post ∧ locate labels tabs = pre.length := by
  induction tabs with
  | nil => contradiction
  | cons l ls ih =>
    by_cases he : labels = l
    · subst l; exact ⟨[], ls.flatten, by simp, by simp [locate]⟩
    · obtain ⟨pre,post,hx,ho⟩ := ih ((List.mem_cons.mp h).resolve_left he)
      exact ⟨l++pre,post,by simp [hx],by simp [locate,he,ho]⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
end

-- DispatchOps
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
def Runs (P : OracleProgram) (C : Corpus) (x y : Config w) (n : ℕ) (out : List ℕ) :=
  Sends P C (fun _ => False) x y n out
theorem Runs.thenRun {a b : List ℕ} (h : Runs P C x y n a) (g : Runs P C y z d b) :
    Runs P C x z (n+d) (a++b) := Sends.chain h g
theorem Runs.emptyLeft {a : List ℕ} (h : Runs P C x y n []) (g : Runs P C y z d a) :
    Runs P C x z (n+d) a := h.thenRun g
theorem Runs.emptyRight {a : List ℕ} (h : Runs P C x y n a) (g : Runs P C y z d []) :
    Runs P C x z (n+d) a := by simpa only [List.append_nil] using h.thenRun g
theorem Runs.weaken {a : List ℕ} (h : Runs P C x y n a) (g : n ≤ d) : Runs P C x y d a :=
  Sends.weaken h (fun _ h => h) g
theorem ofMoves (h : Moves P C x y) : Runs P C x y 1 [] :=
  h.sends (fun _ hp => False.elim hp)
theorem ofAssign (C : Corpus) (r : ℕ) (v : BitVec w)
    (h : step P C x = x.assign r v) (hs : ¬Completed P x) :
    Runs P C x (x.assign r v) 1 [] := by
  refine ⟨1,le_rfl,h,?_,?_,by simp [DynBrooks.Config.assign]⟩
  · intro l hl
    have : l = 0 := by omega
    subst l;exact hs
  · intro l hl
    rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    · rw [show run P C x 1 = _ from h]
      exact ⟨rfl,fun _ hp => False.elim hp⟩
def Put (P : OracleProgram) (C : Corpus) (x y : Config w) (r : ℕ) (v : BitVec w) :=
  Runs P C x y 1 [] ∧ y.pc = x.pc+1 ∧ y.mem r = v ∧ ∀ j, j ≠ r → y.mem j = x.mem j
theorem mkPut (C : Corpus) (r : ℕ) (v : BitVec w)
    (h : step P C x = x.assign r v) (hs : ¬Completed P x) :
    ∃ y, Put P C x y r v :=
  ⟨_,ofAssign C r v h hs,rfl,assign_mem_self _ _ _,fun j hj => assign_mem_ne x r j _ hj⟩
theorem load (C : Corpus) (h : P[x.pc]? = some (.word (.load r i))) :
    ∃ y, Put P C x y r (x.mem (x.mem i).toNat) :=
  mkPut C r _ (s4b_step_load _ _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp))
theorem store (C : Corpus) (h : P[x.pc]? = some (.word (.store i r))) :
    ∃ y, Put P C x y (x.mem i).toNat (x.mem r) := by
  apply mkPut C _ _ _ (s4b_not_completed_at _ _ _ h (by simp))
  rw [step_word P C x _ h]
  simp [DynBrooks.step,List.getElem?_map,h,underlying]
theorem add (C : Corpus) (h : P[x.pc]? = some (.word (.add r i j))) :
    ∃ y, Put P C x y r (x.mem i + x.mem j) :=
  mkPut C r _ (s4b_step_add _ _ _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp))
theorem sub (C : Corpus) (h : P[x.pc]? = some (.word (.sub r i j))) :
    ∃ y, Put P C x y r (x.mem i - x.mem j) :=
  mkPut C r _ (s4b_step_sub _ _ _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp))
theorem jmp (C : Corpus) (h : P[x.pc]? = some (.word (.jmp q))) :
    Runs P C x {x with pc := q} 1 [] :=
  ofMoves (jumpMove (x := x) C h)
theorem at_reloc {L : List Instr} (h : s4b_AtO P p L) (he : p = q) : s4b_AtO P q L :=
  he ▸ h
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {base limit sp : ℕ}
def Layout (base limit : ℕ) (w : ℕ) :=
  128 ≤ base ∧ base ≤ limit ∧ limit < 2^(w-1) ∧ 1 ≤ w
def Stack (x : Config w) (base limit sp : ℕ) :=
  Layout base limit w ∧ base ≤ sp ∧ sp ≤ limit ∧ (x.mem 20).toNat = sp ∧
    (x.mem 25).toNat = base ∧ (x.mem 26).toNat = 1 ∧ x.mem 27 = 0 ∧
    ∀ i, sp ≤ i → i < limit → x.mem i = 0
def Protected (saved : List ℕ) (x y : Config w) :=
  ∀ i, i ∈ saved ∨ i = 20 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ 128 ≤ i → y.mem i = x.mem i
def Shifted (x y : Config w) (sp last : ℕ) :=
  ∀ i, i ≠ 20 → (i < sp ∨ last ≤ i) → y.mem i = x.mem i
theorem Protected.stack {regs : List ℕ} (h : Protected regs x y) (hs : Stack x base limit sp) :
    Stack y base limit sp := by
  obtain ⟨hl,hb,hp,h20,h25,h26,h27,hz⟩ := hs
  refine ⟨hl,hb,hp,?_,?_,?_,?_,?_⟩
  · rw [h _ (by simp),h20]
  · rw [h _ (by simp),h25]
  · rw [h _ (by simp),h26]
  · rw [h _ (by simp),h27]
  · intro i hi hu
    have hbase := hl.1
    rw [h _ (by right;omega),hz _ hi hu]
theorem Shifted.compose (h : Shifted x y i j) (g : Shifted y z j n)
    (h1 : i ≤ j) (h2 : j ≤ n) : Shifted x z i n := by
  intro k hk hb
  rw [g k hk (by omega),h k hk (by omega)]
theorem Stack.lo (h : Stack x base limit sp) : 128 ≤ sp := h.1.1.trans h.2.1
theorem Stack.ptr (h : Stack x base limit sp) : (x.mem 20).toNat = sp := h.2.2.2.1
theorem Stack.one (h : Stack x base limit sp) : (x.mem 26).toNat = 1 := h.2.2.2.2.2.1
theorem Stack.zero (h : Stack x base limit sp) : x.mem 27 = 0 := h.2.2.2.2.2.2.1
theorem Stack.fit (h : Stack x base limit sp) : limit < 2^w := by
  have := s4b_pow_half h.1.2.2.2
  have := h.1.2.2.1
  omega
theorem Stack.withShift (hs : Stack x base limit sp) (h : Shifted x y sp n)
    (lo : sp ≤ n) (hi : n ≤ limit) (p : (y.mem 20).toNat = n) :
    Stack y base limit n := by
  obtain ⟨hl,hb,_,_,h25,h26,h27,hz⟩ := hs
  have := hl.1
  refine ⟨hl,by omega,hi,p,?_,?_,?_,?_⟩
  · rw [h 25 (by decide) (by omega),h25]
  · rw [h 26 (by decide) (by omega),h26]
  · rw [h 27 (by decide) (by omega),h27]
  · intro i h1 h2
    rw [h i (by omega) (by omega),hz _ (by omega) h2]
theorem push_one (C : Corpus) (hs : Stack x base limit sp) (room : sp < limit)
    (h0 : P[x.pc]? = some (.word (.store 20 r))) (h1 : P[x.pc+1]? = some (.word (.add 20 20 26))) :
    ∃ y, Runs P C x y 2 [] ∧ y.pc = x.pc+2 ∧ Stack y base limit (sp+1) ∧
      Shifted x y sp (sp+1) ∧ y.mem sp = x.mem r := by
  have hlo := hs.lo
  obtain ⟨u,hu,pu,mu,fu⟩ := store (x := x) C h0
  rw [hs.ptr] at mu fu
  have h1' : P[u.pc]? = some (.word (.add 20 20 26)) := by rw [pu];exact h1
  obtain ⟨y,hy,py,my,fy⟩ := add (x := u) C h1'
  have sh : Shifted x y sp (sp+1) := by
    intro i hi h
    rw [fy _ hi,fu _ (by omega)]
  refine ⟨y,hu.emptyLeft hy,by rw [py,pu],hs.withShift sh (by omega) room ?_,sh,?_⟩
  · rw [my,fu 20 (by omega),fu 26 (by omega)]
    have := hs.fit
    rw [MachineLemmas.toNat_add_of_lt _ _ (by rw [hs.ptr,hs.one];omega),hs.ptr,hs.one]
  · rw [fy _ (by omega),mu]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {base limit sp : ℕ}
theorem pop_one (C : Corpus) (hs : Stack x base limit (sp+1))
    (lo : 128 ≤ sp) (hr : r ≤ 21) (hne : r ≠ 20)
    (h0 : P[x.pc]? = some (.word (.sub 20 20 26)))
    (h1 : P[x.pc+1]? = some (.word (.load r 20)))
    (h2 : P[x.pc+2]? = some (.word (.store 20 27))) :
    ∃ y, Runs P C x y 3 [] ∧ y.pc = x.pc+3 ∧ (y.mem 20).toNat = sp ∧
      y.mem r = x.mem sp ∧ y.mem sp = 0 ∧
      ∀ i, i ≠ 20 → i ≠ sp → i ≠ r → y.mem i = x.mem i := by
  obtain ⟨u,hu,pu,mu,fu⟩ := sub (x := x) C h0
  have hpu : (u.mem 20).toNat = sp := by
    rw [mu,MachineLemmas.toNat_sub_of_le _ _ (by rw [hs.ptr,hs.one];omega),hs.ptr,hs.one]
    omega
  have h1' : P[u.pc]? = some (.word (.load r 20)) := by rw [pu];exact h1
  obtain ⟨v,hv,pv,mv,fv⟩ := load (x := u) C h1'
  have hpv : (v.mem 20).toNat = sp := by rw [fv _ (by omega),hpu]
  have h2' : P[v.pc]? = some (.word (.store 20 27)) := by rw [pv,pu];exact h2
  obtain ⟨y,hy,py,my,fy⟩ := store (x := v) C h2'
  rw [hpv] at my fy
  refine ⟨y,(hu.emptyLeft hv).emptyLeft hy,by rw [py,pv,pu],?_,?_,?_,?_⟩
  · rw [fy _ (by omega),hpv]
  · rw [fy _ (by omega),mv,hpu,fu _ (by omega)]
  · rw [my,fv _ (by omega),fu _ (by omega),hs.zero]
  · intro i h20 hsp hr'
    rw [fy i hsp,fv i hr',fu i h20]
theorem restore {u : Config w} {rs : List ℕ} (hs : Stack x base limit sp) (room : sp < limit)
    (sh : Shifted x y sp (sp+1)) (stored : y.mem sp = x.mem r)
    (held : Protected rs y z)
    (ptr : (u.mem 20).toNat = sp) (valr : u.mem r = z.mem sp) (clear : u.mem sp = 0)
    (hf : ∀ i, i ≠ 20 → i ≠ sp → i ≠ r → u.mem i = z.mem i) :
    Protected (r::rs) x u := by
  intro i hi
  have lo := hs.lo
  by_cases h20 : i = 20
  · subst i
    exact BitVec.eq_of_toNat_eq (ptr.trans hs.ptr.symm)
  by_cases he : i = sp
  · subst i
    exact clear.trans (hs.2.2.2.2.2.2.2 sp le_rfl room).symm
  by_cases hr : i = r
  · subst i
    rw [valr,held sp (by right;omega),stored]
  have hi' : i ∈ rs ∨ i = 20 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ 128 ≤ i := by
    simpa [hr] using hi
  rw [hf _ h20 he hr,held i hi',sh i h20 (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {base limit sp : ℕ}
def save : List ℕ → List Instr
  | [] => []
  | r::rs => [.store 20 r,.add 20 20 26] ++ save rs
def unwind : List ℕ → List Instr
  | [] => []
  | r::rs => unwind rs ++ [.sub 20 20 26,.load r 20,.store 20 27]
theorem unwind_len (rs : List ℕ) : (unwind rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons i rs ih => simp [unwind,ih,Nat.mul_succ]
theorem suspend (C : Corpus) (rs : List ℕ) (ret : ℕ) (out : List ℕ)
    (regs : ∀ i ∈ rs, i ≤ 21 ∧ i ≠ 20)
    (a : s4b_AtO P x.pc (save rs)) (b : s4b_AtO P ret (unwind rs))
    (hs : Stack x base limit sp) (room : sp+rs.length ≤ limit)
    (child : ∀ u, u.pc = x.pc+2*rs.length → Stack u base limit (sp+rs.length) →
      Shifted x u sp (sp+rs.length) →
      ∃ v, Runs P C u v n out ∧ v.pc = ret ∧ Protected [] u v) :
    ∃ y, Runs P C x y (n+5*rs.length) out ∧ y.pc = ret+3*rs.length ∧ Protected rs x y := by
  induction rs generalizing x sp with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    exact child x rfl hs (fun _ _ _ => rfl)
  | cons i rs ih =>
    rw [save] at a
    rw [unwind] at b
    have ap : s4b_AtO P x.pc [.store 20 i,.add 20 20 26] := at_left a
    have bp : s4b_AtO P (ret+3*rs.length) [.sub 20 20 26,.load i 20,.store 20 27] :=
      at_reloc (at_right b) (by rw [unwind_len])
    rw [List.length_cons] at *
    have hi := regs i (by simp)
    obtain ⟨u,hu,pu,su,fu,mu⟩ := push_one (P := P) (r := i) C hs (by omega)
      (ap 0 (by simp)) (ap 1 (by simp))
    have au : s4b_AtO P u.pc (save rs) := at_reloc (at_right a) pu.symm
    have inner : ∀ v, v.pc = u.pc+2*rs.length → Stack v base limit (sp+1+rs.length) →
        Shifted u v (sp+1) (sp+1+rs.length) →
        ∃ z, Runs P C v z n out ∧ z.pc = ret ∧ Protected [] v z := by
      intro v pv sv fv
      have hh := fu.compose fv (by omega) (by omega)
      rw [show sp+1+rs.length = sp+(rs.length+1) by omega] at sv hh
      exact child v (by omega) sv hh
    obtain ⟨v,hv,pv,fv⟩ := ih (fun r hr => regs r (by simp [hr])) au (at_left b) su (by omega) inner
    have sv := fv.stack su
    obtain ⟨y,hy,py,yp,yr,yz,yf⟩ := pop_one (P := P) C sv hs.lo hi.1 hi.2
      (by rw [pv];exact bp 0 (by simp))
      (by rw [pv];exact bp 1 (by simp))
      (by rw [pv];exact bp 2 (by simp))
    exact ⟨y,((hu.emptyLeft hv).emptyRight hy).weaken (by omega),by omega,
      restore hs (by omega) fu mu fv yp yr yz yf⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {base limit sp : ℕ}
structure Ports where
  enter : ℕ
  resume : ℕ
  push : ℕ
  pop : ℕ
  done : ℕ
  exit : ℕ
def kept : List ℕ := [17,18,19,21]
def invoke (enter : ℕ) : List Instr :=
  [.add 17 22 27,.add 18 23 27,.add 19 24 27,.add 21 27 27,.jmp enter]
def advance (resume : ℕ) : List Instr := [.add 21 21 26,.jmp resume]
def close (pop exit : ℕ) : List Instr := [.sub 28 25 20,.bltz 28 pop,.jmp exit]
def Installed (P : OracleProgram) (a : Ports) :=
  s4b_AtO P a.push (save kept ++ invoke a.enter) ∧
  s4b_AtO P a.pop (unwind kept ++ advance a.resume) ∧
  s4b_AtO P a.done (close a.pop a.exit)
structure Task (w : ℕ) where
  pattern : BitVec w
  table : BitVec w
  offset : BitVec w
def assigned (t : Task w) (x : Config w) (i : ℕ) :=
  x.mem 17 = t.pattern ∧ x.mem 18 = t.table ∧ x.mem 19 = t.offset ∧ (x.mem 21).toNat = i
def incoming (t : Task w) (x : Config w) :=
  x.mem 22 = t.pattern ∧ x.mem 23 = t.table ∧ x.mem 24 = t.offset
theorem Protected.assigned {t : Task w} (h : Protected kept x y)
    (hx : assigned t x i) : assigned t y i := by
  unfold Dispatch.assigned
  rw [h 17 (by simp [kept]),h 18 (by simp [kept]),h 19 (by simp [kept]),h 21 (by simp [kept])]
  exact hx
theorem Protected.weaken {rs : List ℕ} (h : Protected rs x y) : Protected [] x y := by
  intro i hi
  apply h
  exact Or.inr (hi.resolve_left (by simp))
theorem Protected.join {rs : List ℕ} (h : Protected rs x y) (g : Protected rs y z) :
    Protected rs x z := fun k hk => (g k hk).trans (h k hk)
theorem lock {a : BitVec w} (h : Put P C x y i a) (hi : i ≤ 24) (hne : i ≠ 20) :
    Protected [] x y := by
  intro j hj
  simp only [List.not_mem_nil,false_or] at hj
  exact h.2.2.2 j (by omega)
theorem copy (C : Corpus) (h : P[x.pc]? = some (.word (.add r i 27)))
    (h0 : x.mem 27 = 0) : ∃ y, Put P C x y r (x.mem i) := by
  obtain ⟨y,hy⟩ := add (x := x) C h
  simp [h0] at hy
  exact ⟨_,hy⟩
theorem invoke_run (C : Corpus) (t : Task w) (hs : Stack x base limit sp)
    (h : s4b_AtO P x.pc (invoke n)) (hi : incoming t x) :
    ∃ y, Runs P C x y 5 [] ∧ y.pc = n ∧ assigned t y 0 ∧ Protected [] x y := by
  obtain ⟨u,hu⟩ := copy (P := P) (x := x) (r := 17) (i := 22) C (h 0 (by simp [invoke])) hs.zero
  have su := lock hu (by decide) (by decide)
  obtain ⟨v,hv⟩ := copy (P := P) (x := u) (r := 18) (i := 23) C
    (by rw [hu.2.1];exact h 1 (by simp [invoke])) (su.stack hs).zero
  have sv := su.join (lock hv (by decide) (by decide))
  obtain ⟨z,hz⟩ := copy (P := P) (x := v) (r := 19) (i := 24) C
    (by rw [hv.2.1,hu.2.1];exact h 2 (by simp [invoke])) (sv.stack hs).zero
  have sz := sv.join (lock hz (by decide) (by decide))
  obtain ⟨s,hs'⟩ := copy (P := P) (x := z) (r := 21) (i := 27) C
    (by rw [hz.2.1,hv.2.1,hu.2.1];exact h 3 (by simp [invoke])) (sz.stack hs).zero
  have ss := sz.join (lock hs' (by decide) (by decide))
  have hj := jmp (P := P) (x := s) (q := n) C
    (by rw [hs'.2.1,hz.2.1,hv.2.1,hu.2.1];exact h 4 (by simp [invoke]))
  refine ⟨_,(((hu.1.emptyLeft hv.1).emptyLeft hz.1).emptyLeft hs'.1).emptyLeft hj,rfl,?_,ss⟩
  change assigned t s 0
  unfold assigned
  rw [hs'.2.2.2 17 (by decide),hs'.2.2.2 18 (by decide),hs'.2.2.2 19 (by decide),
    hs'.2.2.1,(sz.stack hs).zero,hz.2.2.2 17 (by decide),hz.2.2.2 18 (by decide),hz.2.2.1,
    hv.2.2.2 17 (by decide),hv.2.2.2 24 (by decide),hv.2.2.1,
    hu.2.2.2 23 (by decide),hu.2.2.2 24 (by decide),hu.2.2.1]
  exact ⟨hi.1,hi.2.1,hi.2.2,rfl⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {base limit sp : ℕ}
theorem advance_run (C : Corpus) {t : Task w} (hs : Stack x base limit sp)
    (ha : assigned t x i) (hi : i+1 < 2^w) (h : s4b_AtO P x.pc (advance n)) :
    ∃ y, Runs P C x y 2 [] ∧ y.pc = n ∧ assigned t y (i+1) ∧ Protected [17,18,19] x y := by
  obtain ⟨u,hu,pu,mu,fu⟩ := add (P := P) (x := x) (r := 21) (i := 21) (j := 26) C
    (h 0 (by simp [advance]))
  have hj := jmp (P := P) (x := u) (q := n) C (by rw [pu];exact h 1 (by simp [advance]))
  refine ⟨_,hu.emptyLeft hj,rfl,?_,?_⟩
  · change assigned t u (i+1)
    unfold assigned
    rw [fu 17 (by decide),fu 18 (by decide),fu 19 (by decide),mu,
      MachineLemmas.toNat_add_of_lt _ _ (by rw [hs.one,ha.2.2.2]; exact hi),hs.one,ha.2.2.2]
    exact ⟨ha.1,ha.2.1,ha.2.2.1,rfl⟩
  · intro j hj'
    simp at hj'
    exact fu _ (by omega)
def destination (a : Ports) (base sp : ℕ) := if base < sp then a.pop else a.exit
theorem close_run (C : Corpus) (a : Ports) (hs : Stack x base limit sp) (pc : x.pc = a.done)
    (h : Installed P a) :
    ∃ y, Runs P C x y 3 [] ∧ y.pc = destination a base sp ∧ Protected [] x y := by
  have h0 : P[x.pc]? = some (.word (.sub 28 25 20)) := by
    rw [pc];exact h.2.2 0 (by simp [close])
  obtain ⟨u,hu,pu,mu,fu⟩ := sub (x := x) C h0
  have hu' : Protected [] x u := by intro j hj; simp at hj;exact fu j (by omega)
  have h1 : P[u.pc]? = some (.word (.bltz 28 a.pop)) := by
    rw [pu,pc];exact h.2.2 1 (by simp [close])
  have h25 : (x.mem 25).toNat = base := hs.2.2.2.2.1
  have hp := hs.2.2.1.trans_lt hs.1.2.2.1
  by_cases he : base < sp
  · have htake := takeMove (x := u) C h1 (by
      rw [mu]
      exact s4b_msb_sub_lt _ _ hs.1.2.2.2 (by rw [h25,hs.ptr];exact he) (by rw [hs.ptr];exact hp))
    exact ⟨_,(hu.emptyLeft (ofMoves htake)).weaken (by decide),by simp [destination,he],hu'⟩
  · have hfall := fallMove (x := u) C h1 (by
      rw [mu]
      exact s4b_msb_sub_ge _ _ (by rw [h25,hs.ptr];omega)
        (by rw [h25]; exact hs.2.1.trans_lt hp))
    let v := {u with pc := u.pc+1}
    have hj := jmp (P := P) (x := v) (q := a.exit) C (by
      change P[u.pc+1]? = _
      rw [pu,pc];exact h.2.2 2 (by simp [close]))
    exact ⟨_,(hu.emptyLeft (ofMoves hfall)).emptyLeft hj,by simp [destination,he],hu'⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {base limit sp : ℕ}
def Launched (a : Ports) (base limit sp : ℕ) (child : Task w) (x y : Config w) :=
  y.pc = a.enter ∧ assigned child y 0 ∧ Stack y base limit (sp+4) ∧
  ∀ j ≥ 128, j < sp ∨ sp+4 ≤ j → y.mem j = x.mem j
theorem call_child (C : Corpus) (a : Ports) (code : Installed P a)
    (out : List ℕ) (parent child : Task w) (pc : x.pc = a.push)
    (hs : Stack x base limit sp) (room : sp+4 ≤ limit)
    (hp : assigned parent x i) (hi : i+1 < 2^w) (hc : incoming child x)
    (go : ∀ u, Launched a base limit sp child x u →
      ∃ v, Runs P C u v n out ∧ v.pc = destination a base (sp+4) ∧ Protected [] u v) :
    ∃ z, Runs P C x z (n+27) out ∧ z.pc = a.resume ∧ assigned parent z (i+1) ∧
      Protected [17,18,19] x z := by
  have hsave : s4b_AtO P x.pc (save kept) := at_reloc (at_left code.1) pc.symm
  have hreg : ∀ j ∈ kept, j ≤ 21 ∧ j ≠ 20 := by intro j hj;simp [kept] at hj;omega
  have go' : ∀ u, u.pc = x.pc+2*kept.length → Stack u base limit (sp+kept.length) →
      Shifted x u sp (sp+kept.length) →
      ∃ v, Runs P C u v (n+5) out ∧ v.pc = a.pop ∧ Protected [] u v := by
    intro u pu su fu
    have lo := hs.lo
    have hinc : incoming child u := by
      unfold incoming
      rw [fu 22 (by decide) (by left;omega),fu 23 (by decide) (by left;omega),
        fu 24 (by decide) (by left;omega)]
      exact hc
    have hcode : s4b_AtO P u.pc (invoke a.enter) := at_reloc (at_right code.1)
      (by rw [pu,pc];rfl)
    obtain ⟨z,hz,pz,az,fz⟩ := invoke_run C child su hcode hinc
    have hz' : Launched a base limit sp child x z := by
      refine ⟨pz,az,fz.stack su,?_⟩
      intro j hj hj'
      rw [fz j (by right;omega),fu j (by omega) hj']
    obtain ⟨v,hv,pv,fv⟩ := go z hz'
    have hlt := hs.2.1
    rw [destination,if_pos (by omega)] at pv
    exact ⟨v,(hz.emptyLeft hv).weaken (by omega),pv,fz.join fv⟩
  obtain ⟨u,hu,pu,fu⟩ := suspend C kept a.pop out hreg hsave (at_left code.2.1) hs room go'
  have hadv : s4b_AtO P u.pc (advance a.resume) :=
    at_reloc (at_right code.2.1) (by rw [pu,unwind_len])
  obtain ⟨v,hv,pv,av,fv⟩ := advance_run C (fu.stack hs) (fu.assigned hp) hi hadv
  have fx : Protected [17,18,19] x u := by
    intro j hj
    apply fu
    simp [kept] at hj ⊢
    omega
  exact ⟨v,hu.emptyRight hv,pv,av,fx.join fv⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- DispatchDriver
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
abbrev Request := ℕ × State
def siblings (edit : Bool) : Request → List Request
  | (0,_) => []
  | (k+1,pat,rows) =>
    if rows = [] then [] else
      (lower edit rows pat).map (fun s => (k,s)) ++ [(k+1,(tie edit rows pat).next)]
def first (edit : Bool) : Request → Trace
  | (0,s) => exactLayer s
  | (_+1,pat,rows) => if rows = [] then blank else initial edit rows pat
def wire (tabs : Tables) (t : Trace) := encode (emit tabs t)
def localWords (tabs : Tables) (edit : Bool) (r : Request) := wire tabs (first edit r)
def answer (tabs : Tables) (edit : Bool) (r : Request) := wire tabs (query edit r.1 r.2)
def calls (edit : Bool) (r : Request) := (query edit r.1 r.2).calls
theorem wire_add (tabs : Tables) (t u : Trace) :
    wire tabs (t.add u) = wire tabs t ++ wire tabs u := by
  simp only [wire,emit,Trace.add,List.flatMap_append,s4b_encode_append]
theorem wire_gather (tabs : Tables) (f : State → Trace) (xs : List State) :
    wire tabs (gatherTrace f xs) = xs.flatMap (fun s => wire tabs (f s)) ∧
      (gatherTrace f xs).calls = (xs.map (fun s => (f s).calls)).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons s xs ih =>
    rw [show gatherTrace f (s::xs) = (f s).add (gatherTrace f xs) by rfl,
      wire_add,ih.1,List.flatMap_cons,List.map_cons,List.sum_cons]
    exact ⟨rfl,congrArg ((f s).calls + ·) ih.2⟩
theorem same_walk (edit : Bool) (prev : State → Trace) (i j : ℕ) (s : State)
    (h1 : s.2.length < 2^i) (h2 : s.2.length < 2^j) :
    walk edit prev i s = walk edit prev j s := by
  induction i generalizing j s with
  | zero =>
    have he : s.2 = [] := List.eq_nil_of_length_eq_zero (by rw [pow_zero] at h1; omega)
    cases j <;> simp [walk,he]
  | succ i ih =>
    cases j with
    | zero =>
      have he : s.2 = [] := List.eq_nil_of_length_eq_zero (by rw [pow_zero] at h2;omega)
      simp [walk,he]
    | succ j =>
      have ht := tie_half edit s.2 s.1
      rw [Nat.pow_succ] at h1 h2
      simp only [walk,visit,ih j (tie edit s.2 s.1).next (by omega) (by omega)]
theorem query_unfold (edit : Bool) (k : ℕ) (pat : Word) (db : List Entry) (hn : db ≠ []) :
    query edit (k+1) (pat,db) =
      ((initial edit db pat).add (gatherTrace (query edit k) (lower edit db pat))).add
        (query edit (k+1) (tie edit db pat).next) := by
  let t := (tie edit db pat).next
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) db.length
  have h2 : 2*t.2.length ≤ db.length := tie_half edit db pat
  rw [Nat.pow_succ] at h1
  have he := same_walk edit (query edit k) (Nat.log 2 db.length) (depth t.2.length) t
    (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  rw [query,query]
  change walk edit _ (Nat.log 2 db.length+1) _ = _
  rw [walk,if_neg hn,visit]
  exact congrArg _ he
theorem plan_correct (tabs : Tables) (edit : Bool) (r : Request) :
    answer tabs edit r = localWords tabs edit r ++ (siblings edit r).flatMap (answer tabs edit) ∧
    calls edit r = (siblings edit r).length + ((siblings edit r).map (calls edit)).sum := by
  rcases r with ⟨_|k,pat,db⟩
  · simp [answer,localWords,first,siblings,calls,query]
    unfold exactLayer;split <;> rfl
  by_cases he : db = []
  · subst db
    simp [answer,localWords,first,siblings,calls,query,depth,walk,blank]
  have h := wire_gather tabs (query edit k) (lower edit db pat)
  simp only [answer,localWords,first,siblings,calls,if_neg he,query_unfold edit k pat db he,
    wire_add,h.1,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,List.length_append,List.length_map,List.length_cons,
    List.length_nil,List.map_append,List.map_cons,List.map_nil,List.map_map,List.sum_append,
    List.sum_cons,List.sum_nil,Function.comp_def]
  refine ⟨trivial,?_⟩
  simp only [Trace.add,initial,h.2]
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
open GroupRouting
theorem member_size (bs : List Bucket) (ps : List Piece) (t : Piece) (ht : t ∈ ps) :
    (pieceRows bs t).length ≤ (ps.flatMap (pieceRows bs)).length := by
  induction ps with
  | nil => contradiction
  | cons r ps ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp ht with rfl|h
    · omega
    · have := ih h
      omega
theorem part_size (db : List Entry) (key : Entry → ℕ) (q : ℕ) (t : Piece)
    (ht : let g := ErrataBuckets.splitAt (bins key db) q
          t ∈ g.lower ∨ t ∈ g.upper) :
    (pieceRows (bins key db) t).length ≤ db.length := by
  let h := bucket_partition_local key db q
  rcases ht with h1|h1
  · exact (member_size _ _ t h1).trans (h.1.length_eq.le.trans (List.length_filter_le _ _))
  · exact (member_size _ _ t h1).trans (h.2.2.1.length_eq.le.trans (List.length_filter_le _ _))
theorem outside_size (edit : Bool) (db : List Entry) (p : Word) (s : State)
    (hs : s ∈ outside edit db p) : s.2.length ≤ 3*db.length := by
  unfold outside children at hs
  rcases List.mem_append.mp hs with h|h
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact (expand_size _ _ _).trans (Nat.mul_le_mul_left 3 (part_size db (off db) (cut db p) t (.inl ht)))
  · split at h
    · contradiction
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact (part_size db (off db) (cut db p) t (.inr ht)).trans (by omega)
theorem misses_size (edit : Bool) (x : ℕ) (p : Word) (db : List Entry) (s : State)
    (hs : s ∈ misses edit x p db) : s.2.length ≤ db.length := by
  cases edit
  · simp [misses] at hs
    subst s; exact peel_le _
  · simp [misses] at hs
    rcases hs with rfl|rfl|rfl
    · exact le_rfl
    · exact peel_le _
    · exact peel_le _
theorem tie_size (edit : Bool) (db : List Entry) (p : Word) (s : State)
    (hs : s ∈ (tie edit db p).kids) : s.2.length ≤ db.length := by
  unfold tie at hs
  cases he : p.drop (cut db p) with
  | nil => simp [he] at hs
  | cons x xs =>
    rw [he] at hs
    by_cases h : cut db p = (ref db).length
    · simp only [if_pos h,NextLetter.dispatch,side] at hs
      rcases List.mem_append.mp hs with hl|hu
      · obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hl
        exact (misses_size _ _ _ _ _ hm).trans
          ((part_size _ tag (x+1) t (.inl ht)).trans (terminalRows_le db))
      · obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hu
        exact (misses_size _ _ _ _ _ hm).trans
          ((part_size _ tag (x+1) t (.inr ht)).trans (terminalRows_le db))
    · simp [h] at hs
theorem lower_size (edit : Bool) (db : List Entry) (p : Word) (s : State)
    (hs : s ∈ lower edit db p) : s.2.length ≤ 3*db.length := by
  rcases List.mem_append.mp hs with h|h
  · exact outside_size edit db p s h
  · exact (tie_size edit db p s h).trans (by omega)
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
def height (n : ℕ) := if n = 0 then 0 else depth n
def rank (r : Request) := 3*r.1 + height r.2.2.length
theorem height_tripled {m n : ℕ} (hn : 0 < n) (h : m ≤ 3*n) :
    height m ≤ height n + 2 := by
  unfold height
  rw [if_neg hn.ne']
  split
  · omega
  · rename_i hm
    have hn' : n < 2^(depth n) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hs : m < 2^(depth n+2) := by rw [Nat.pow_add];omega
    exact Nat.log_lt_of_lt_pow hm hs
theorem height_half {m n : ℕ} (hn : 0 < n) (h : 2*m ≤ n) :
    height m < height n := by
  unfold height
  rw [if_neg hn.ne']
  split
  · exact Nat.succ_pos _
  · rename_i hm
    have hn' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [Nat.pow_succ] at hn'
    exact Nat.lt_succ_of_le (Nat.log_lt_of_lt_pow hm (by omega))
theorem child_rank (edit : Bool) (r s : Request) (hs : s ∈ siblings edit r) :
    rank s < rank r := by
  rcases r with ⟨_|k,p,db⟩
  · simp [siblings] at hs
  by_cases he : db = []
  · simp [siblings,he] at hs
  have hn := List.length_pos_iff.mpr he
  rw [siblings,if_neg he] at hs
  rcases List.mem_append.mp hs with h|h
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have h := height_tripled hn (lower_size edit db p u hu)
    simp only [rank];omega
  · obtain rfl := List.mem_singleton.mp h
    have h := height_half hn (tie_half edit db p)
    exact Nat.add_lt_add_left h _
theorem steps_cap (edit : Bool) (p : Word) (db : List Entry) :
    steps edit db p ≤ 2*depth db.length := by
  have hl : (outer db p).steps ≤ depth db.length :=
    (bucket_partition_local (off db) db (cut db p)).2.2.2.1
  have hr : (tie edit db p).steps ≤ depth db.length := by
    unfold tie
    cases hdrop : p.drop (cut db p) with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      simp only [hdrop]
      split
      · have h := (bucket_partition_local tag (terminalRows db) (x+1)).2.2.2.1
        exact h.trans (Nat.succ_le_succ (Nat.log_mono_right (terminalRows_le db)))
      · exact Nat.zero_le _
  unfold steps;omega
theorem sibling_cap (edit : Bool) (r : Request) : (siblings edit r).length ≤ 14*rank r := by
  rcases r with ⟨_|k,p,db⟩
  · exact Nat.zero_le _
  by_cases he : db = []
  · simp [siblings,he]
  have lo := lower_length edit db p
  have st := steps_cap edit p db
  have hn := List.length_pos_iff.mpr he
  simp only [siblings,if_neg he,List.length_append,List.length_map,List.length_singleton,rank,
    height,if_neg hn.ne']
  omega
theorem rank_cap (k N : ℕ) (p : Word) (db : List Entry)
    (hn : db.length ≤ N) (hk : k ≤ Nat.log 2 N) :
    rank (k,p,db) ≤ 4 * (Nat.log 2 N+1) := by
  have := Nat.log_mono_right (b := 2) hn
  simp only [rank,height,depth]
  split <;> omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
variable {w : ℕ}
structure Driver (w : ℕ) where
  P : OracleProgram
  C : Corpus
  a : Ports
  base : ℕ
  limit : ℕ
  cost : ℕ
  tabs : Tables
  edit : Bool
  resident : Request → Task w → ℕ → (ℕ → BitVec w) → Prop
  cursor : Request → Task w → ℕ → ℕ → (ℕ → BitVec w) → (ℕ → BitVec w) → Prop
def Active (D : Driver w) (r : Request) (t : Task w) (sp : ℕ) (x : Config w) :=
  x.pc = D.a.enter ∧ assigned t x 0 ∧ Stack x D.base D.limit sp ∧ D.resident r t sp x.mem
def Pending (D : Driver w) (r : Request) (t : Task w) (sp i : ℕ) (x y : Config w) :=
  y.pc = D.a.resume ∧ assigned t y i ∧ Stack y D.base D.limit sp ∧ D.cursor r t sp i x.mem y.mem
structure LocalCode (D : Driver w) : Prop where
  installed : Installed D.P D.a
  start : ∀ {r t sp x}, Active D r t sp x → sp + 8*rank r ≤ D.limit →
    ∃ y, Runs D.P D.C x y D.cost (localWords D.tabs D.edit r) ∧ Pending D r t sp 0 x y
  next : ∀ {r t sp i x y s} (pre post : List Request),
    Pending D r t sp i x y → sp + 8*rank r ≤ D.limit →
    siblings D.edit r = pre ++ s :: post → pre.length = i →
    ∃ u c, Runs D.P D.C y u D.cost [] ∧ u.pc = D.a.push ∧ assigned t u i ∧
      Stack u D.base D.limit sp ∧ incoming c u ∧
      (∀ v, Launched D.a D.base D.limit sp c u v → D.resident s c (sp+4) v.mem) ∧
      (∀ z, Protected [17,18,19] u z → D.cursor r t sp (i+1) x.mem z.mem)
  finish : ∀ {r t sp i x y}, Active D r t sp x → Pending D r t sp i x y →
    sp + 8*rank r ≤ D.limit → (siblings D.edit r).length = i →
    ∃ u, Runs D.P D.C y u D.cost [] ∧ u.pc = D.a.done ∧ Protected [] x u
def price (L : ℕ) (edit : Bool) (r : Request) :=
  2*L+3 + (3*L+30)*calls edit r
def tailCost (L : ℕ) (edit : Bool) (ss : List Request) :=
  L+3 + (3*L+30)*(ss.length + (ss.map (calls edit)).sum)
theorem tail_cons (L : ℕ) (edit : Bool) (s : Request) (ss : List Request) :
    tailCost L edit (s::ss) = L + (price L edit s + 27) + tailCost L edit ss := by
  simp only [tailCost,price,List.length_cons,List.map_cons,List.sum_cons]
  ring
theorem price_eq (tabs : Tables) (L : ℕ) (edit : Bool) (r : Request) :
    price L edit r = L + tailCost L edit (siblings edit r) := by
  rw [price,tailCost,(plan_correct tabs edit r).2]
  omega
def Success (D : Driver w) (r : Request) :=
  ∀ {t sp x}, Active D r t sp x → sp + 8*rank r ≤ D.limit →
    ∃ v, Runs D.P D.C x v (price D.cost D.edit r) (answer D.tabs D.edit r) ∧
      v.pc = destination D.a D.base sp ∧ Protected [] x v
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
variable {w : ℕ}
theorem execute_tail {D : Driver w} (code : LocalCode D) (r : Request)
    (smaller : ∀ s ∈ siblings D.edit r, Success D s) {t sp x}
    (active : Active D r t sp x) (room : sp + 8*rank r ≤ D.limit)
    (ss : List Request) (pre : List Request) (split : siblings D.edit r = pre ++ ss)
    (y : Config w) (pending : Pending D r t sp pre.length x y) :
    ∃ z, Runs D.P D.C y z (tailCost D.cost D.edit ss) (ss.flatMap (answer D.tabs D.edit)) ∧
      z.pc = destination D.a D.base sp ∧ Protected [] x z := by
  induction ss generalizing pre y with
  | nil =>
    obtain ⟨u,hu,pu,fu⟩ := code.finish active pending room (by simp [split])
    obtain ⟨z,hz,pz,fz⟩ := close_run D.C D.a (fu.stack active.2.2.1) pu code.installed
    exact ⟨z,by simpa [tailCost] using hu.emptyLeft hz,pz,fu.join fz⟩
  | cons s ss ih =>
    have mem : s ∈ siblings D.edit r := by rw [split];simp
    have lt := child_rank D.edit r s mem
    have inc : pre.length+1 < 2^w := by
      have hl := active.2.2.1.1
      have fit := hl.2.2.1
      rw [s4b_pow_half hl.2.2.2]
      have cap := sibling_cap D.edit r
      rw [split,List.length_append,List.length_cons] at cap
      omega
    obtain ⟨u,c,hu,pu,au,su,cu,load,back⟩ := code.next pre ss pending room split rfl
    obtain ⟨v,hv,pv,av,fv⟩ := call_child (n := price D.cost D.edit s) D.C D.a code.installed
      (answer D.tabs D.edit s) t c pu su (by omega) au inc cu (by
        intro a ha
        exact smaller s mem (t := c) (sp := sp+4) (x := a)
          ⟨ha.1,ha.2.1,ha.2.2.1,load a ha⟩ (by omega))
    have resume : Pending D r t sp (pre++[s]).length x v := by
      rw [List.length_append,List.length_singleton]
      exact ⟨pv,av,fv.stack su,back v fv⟩
    obtain ⟨z,hz,pz,fz⟩ := ih (pre++[s]) (by simpa using split) v resume
    rw [tail_cons,List.flatMap_cons]
    exact ⟨z,(hu.emptyLeft hv).thenRun hz,pz,fz⟩
theorem driver_succeeds {D : Driver w} (code : LocalCode D) (r : Request) : Success D r := by
  have child : ∀ s ∈ siblings D.edit r, Success D s := by
    intro s hs
    exact driver_succeeds code s
  intro t sp x act room
  obtain ⟨y,hy,py⟩ := code.start act room
  obtain ⟨z,hz,pz,fz⟩ := execute_tail code r child act room (siblings D.edit r) [] rfl y py
  rw [price_eq D.tabs,(plan_correct D.tabs D.edit r).1]
  exact ⟨z,hy.thenRun hz,pz,fz⟩
termination_by rank r
decreasing_by exact child_rank _ _ _ hs
theorem driver_kernel {D : Driver w} (code : LocalCode D) {k N : ℕ} {p : Word} {db : List Entry}
    (tabs : D.tabs = tables D.edit k db) (hn : db.length ≤ N) (hk : k ≤ Nat.log 2 N)
    (size : D.base + 32*(Nat.log 2 N+1) ≤ D.limit) {t : Task w} {x : Config w}
    (active : Active D (k,p,db) t D.base x) :
    ∃ v, Runs D.P D.C x v ((3*D.cost+30)*(1+(query D.edit k (p,db)).calls))
      (encode (intervalsFor D.edit k p db)) ∧ v.pc = D.a.exit ∧ Protected [] x v := by
  have cap := rank_cap k N p db hn hk
  obtain ⟨v,hv,pv,fv⟩ := driver_succeeds code (k,p,db) active (by omega)
  rw [destination,if_neg (Nat.lt_irrefl _)] at pv
  rw [tabs] at hv
  refine ⟨v,hv.weaken ?_,pv,fv⟩
  simp only [price,calls,Nat.mul_add,Nat.mul_one]
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- LiveCore
section
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config)
variable {w : ℕ}
theorem word_growth (P : DynBrooks.Program) (ω : ℕ → BitVec w) (x : Config w) :
    usedCells (DynBrooks.step P ω x) ≤ usedCells x + 1 := by
  have nobump : usedCells x ≤ usedCells x + 1 := le_self_add
  unfold DynBrooks.step
  split
  all_goals first | exact nobump | exact usedCells_assign_le x _ _ | split <;> first | exact nobump | exact usedCells_assign_le x _ _
theorem oracle_growth (P : OracleProgram) (C : Corpus) (x : Config w) :
    usedCells (step P C x) ≤ usedCells x + 1 := by
  unfold step
  split
  all_goals first | exact usedCells_assign_le x _ _ | exact word_growth _ _ x
theorem run_growth (P : OracleProgram) (C : Corpus) (x : Config w) (t : ℕ) :
    usedCells (run P C x t) ≤ usedCells x + t := by
  induction t with
  | zero => simp [run_zero]
  | succ t ih =>
    rw [show run P C x (t+1) = step P C (run P C x t) from
      Function.iterate_succ_apply' _ _ _,Nat.cast_succ,← add_assoc]
    exact (oracle_growth _ _ _).trans (add_le_add_left ih _)
theorem build_growth (P : OracleProgram) (C : Corpus) (input : List ℕ) (w t : ℕ) :
    usedCells (run P C (initConfig w input) t) ≤ t := by
  simpa [usedCells,initConfig] using run_growth P C (initConfig w input) t
theorem query_growth (P : OracleProgram) (C : Corpus) (x ready : Config w)
    (t u : ℕ) (h : usedCells ready ≤ t) (hm : ∀ j ≥ 128, x.mem j = ready.mem j) :
    usedCells (run P C x u) ≤ ((t + 128 + u : ℕ) : ℕ∞) := by
  push_cast
  exact (run_growth P C x u).trans (add_le_add_left ((usedCells_low_slack hm).trans
    (add_le_add_left h _)) _)
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open PairedResources (F)
theorem log_pair {N : ℕ} (hn : 2 ≤ N) :
    1 ≤ Real.logb 2 N ∧ ((Nat.log 2 N : ℝ) + 1) ≤ 2 * Real.logb 2 N := by
  have hl : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by simpa using Real.natLog_le_logb N 2
  have hi : 1 ≤ Nat.log 2 N :=
    (show 1 ≤ Nat.log 2 2 by decide).trans (Nat.log_mono_right (b := 2) hn)
  have hi' : 1 ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hi
  constructor <;> linarith
theorem growth_one {N k : ℕ} (_hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) :
    1 ≤ F 105 (Real.logb 2 N) k := by
  have hl : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by simpa using Real.natLog_le_logb N 2
  have hkk : (k : ℝ) ≤ Nat.log 2 N := by exact_mod_cast hk
  have hpow : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  unfold F
  rw [le_div_iff₀ (by positivity),one_mul]
  exact hpow.trans (pow_le_pow_left₀ (by positivity) (by linarith [(log_pair _hn).1]) k)
noncomputable def factor (build search e : ℕ) : ℝ :=
  ((build : ℝ) + 8 * search + 132) * 2^e
noncomputable def budget (N k build search e : ℕ) : ℝ :=
  factor build search e * F 105 (Real.logb 2 N) k * (Real.logb 2 N)^e
noncomputable def unit (N k e : ℕ) : ℝ :=
  F 105 (Real.logb 2 N) k * ((Nat.log 2 N : ℝ)+1)^e
theorem unit_one {N k : ℕ} (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (e : ℕ) :
    1 ≤ unit N k e :=
  one_le_mul_of_one_le_of_one_le (growth_one hn hk)
    (one_le_pow₀ (by simp))
theorem budget_leeway {N k : ℕ} (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (b s e : ℕ) :
    ((b : ℝ) + 8 * s + 132) * unit N k e ≤ budget N k b s e := by
  have hf := growth_one hn hk
  unfold unit budget factor
  calc
    _ ≤ ((b : ℝ) + 8 * s + 132) *
        (F 105 (Real.logb 2 N) k * (2 * Real.logb 2 N)^e) := by
      gcongr
      exact (log_pair hn).2
    _ = _ := by ring
theorem interval_le {N k : ℕ} (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (b s e : ℕ) :
    2 * F 105 (Real.logb 2 N) k ≤ budget N k b s e := by
  have hf := growth_one hn hk
  have hu := unit_one hn hk e
  have hv : F 105 (Real.logb 2 N) k ≤ unit N k e :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by simp))
  apply le_trans _ (budget_leeway hn hk b s e)
  nlinarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) s]
theorem call_time {N k t q : ℕ} (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (s e : ℕ)
    (hq : (q : ℝ) ≤ 7*F 105 (Real.logb 2 N) k)
    (ht : t ≤ s * (1 + q) * (Nat.log 2 N + 1)^e) :
    (t : ℝ) ≤ 8*s * unit N k e := by
  have hf := growth_one hn hk
  have ht' : (t : ℝ) ≤ (s : ℝ) * (1 + q) * ((Nat.log 2 N : ℝ) + 1)^e := by exact_mod_cast ht
  apply ht'.trans
  unfold unit
  calc
    _ ≤ (s : ℝ) * (8 * F 105 (Real.logb 2 N) k) * ((Nat.log 2 N : ℝ)+1)^e := by
      gcongr; linarith
    _ = _ := by ring
theorem total_time {N k : ℕ} (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (b s e n t u : ℕ)
    (hb : (t : ℝ) ≤ ((n : ℝ)+1) * b * unit N k e)
    (hs : (u : ℝ) ≤ 8*s * unit N k e) :
    (t : ℝ) + 128 + u + 1 ≤ ((n : ℝ)+1) * budget N k b s e ∧
    (u : ℝ) + 1 ≤ budget N k b s e := by
  have hu := unit_one hn hk e
  have h0 : 0 ≤ (b : ℝ) * unit N k e := mul_nonneg (by positivity) (by linarith)
  have h1 : 0 ≤ (s : ℝ) * unit N k e := mul_nonneg (by positivity) (by linarith)
  have hl := budget_leeway hn hk b s e
  have hc : (b : ℝ) * unit N k e + u + 129 ≤ budget N k b s e := by linarith
  refine ⟨?_,by linarith⟩
  have hn' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) n)
  nlinarith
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
def Block (P : OracleProgram) (C : Corpus) (x y : Config w) (n : ℕ) : Prop :=
  run P C x n = y ∧ Silent P C x n ∧ y.input = x.input ∧ y.output = x.output
theorem Block.chain (a : Block P C x y n) (d : Block P C y z i) :
    Block P C x z (n+i) := by
  refine ⟨?_,a.2.1.add (by rw [a.1]; exact d.2.1),d.2.2.1.trans a.2.2.1,
    d.2.2.2.trans a.2.2.2⟩
  rw [Nat.add_comm,run_add,a.1,d.1]
def Put (P : OracleProgram) (C : Corpus) (x y : Config w) (r v : ℕ) : Prop :=
  Block P C x y 1 ∧ y.pc = x.pc+1 ∧ Reg y r v ∧ ∀ a, a ≠ r → y.mem a = x.mem a
theorem put (C : Corpus) (r : ℕ) (a : BitVec w)
    (h : step P C x = x.assign r a) (ns : NoRead P x.pc) (hv : a.toNat = v) :
    ∃ y, Put P C x y r v := by
  refine ⟨_,⟨show run P C x 1 = x.assign r a from h,?_,rfl,rfl⟩,rfl,?_,fun j hj =>
    assign_mem_ne x r j a hj⟩
  · intro j hj; have : j = 0 := by omega
    subst j; exact not_completed_of_noRead ns
  · unfold Reg; rw [assign_mem_self,hv]
theorem put_one (C : Corpus) (h : P[x.pc]? = some (.word (.one r))) (hw : 1 < 2^w) :
    ∃ y, Put P C x y r 1 := by
  apply put C r 1
  · rw [step_word P C x _ h]; simp [DynBrooks.step,List.getElem?_map,h,underlying]
  · intro z; simp [h]
  · exact toNat_ofNat_of_lt hw
theorem put_add (C : Corpus) (h : P[x.pc]? = some (.word (.add r i j)))
    (hi : Reg x i u) (hj : Reg x j v) (hw : u+v < 2^w) :
    ∃ y, Put P C x y r (u+v) := by
  apply put C r (x.mem i + x.mem j)
  · rw [step_word P C x _ h]; simp [DynBrooks.step,List.getElem?_map,h,underlying]
  · intro z; simp [h]
  · unfold Reg at hi hj; rw [BitVec.toNat_add,hi,hj,Nat.mod_eq_of_lt hw]
theorem put_zero (C : Corpus) (h : P[x.pc]? = some (.word (.sub r i i))) :
    ∃ y, Put P C x y r 0 := by
  apply put C r (x.mem i - x.mem i)
  · rw [step_word P C x _ h]; simp [DynBrooks.step,List.getElem?_map,h,underlying]
  · intro z; simp [h]
  · simp
theorem put_sub (C : Corpus) (h : P[x.pc]? = some (.word (.sub r i j)))
    (hi : Reg x i u) (hj : Reg x j v) (hv : v ≤ u) :
    ∃ y, Put P C x y r (u-v) := by
  apply put C r (x.mem i - x.mem j)
  · rw [step_word P C x _ h]; simp [DynBrooks.step,List.getElem?_map,h,underlying]
  · intro z; simp [h]
  · unfold Reg at hi hj
    have hu := (x.mem i).isLt
    rw [BitVec.toNat_sub,hi,hj,show 2^w-v+u = u-v+2^w by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
theorem put_load (C : Corpus) (h : P[x.pc]? = some (.word (.load r i)))
    (hi : Reg x i u) (hv : Reg x u v) :
    ∃ y, Put P C x y r v := by
  apply put C r (x.mem (x.mem i).toNat)
  · rw [step_word P C x _ h]; simp [DynBrooks.step,List.getElem?_map,h,underlying]
  · intro z; simp [h]
  · unfold Reg at hi hv; rw [hi,hv]
theorem put_store (C : Corpus) (h : P[x.pc]? = some (.word (.store i j)))
    (hi : Reg x i u) (hj : Reg x j v) :
    ∃ y, Put P C x y u v := by
  apply put C u (x.mem j)
  · unfold Reg at hi
    rw [step_word P C x _ h]; simp [DynBrooks.step,List.getElem?_map,h,underlying,hi]
  · intro z; simp [h]
  · exact hj
theorem put_length (C : Corpus) (h : P[x.pc]? = some (.length r i))
    (hi : Reg x i u) (hv : (wordAt C u).length < 2^w) :
    ∃ y, Put P C x y r (wordAt C u).length := by
  apply put C r (BitVec.ofNat w (wordAt C (x.mem i).toNat).length)
  · exact step_length P C x r i h
  · intro z; simp [h]
  · unfold Reg at hi; rw [hi]; exact toNat_ofNat_of_lt hv
theorem goto (C : Corpus) (h : P[x.pc]? = some (.word (.jmp b))) :
    Block P C x {x with pc := b} 1 := by
  refine ⟨?_,?_,rfl,rfl⟩
  · change step P C x = _
    rw [step_word P C x _ h]; simp [DynBrooks.step,List.getElem?_map,h,underlying]
  · intro j hj; have : j = 0 := by omega
    subst j; apply not_completed_of_noRead; intro r; simp [run_zero,h]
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
def preamble (dst : ℕ) : OracleProgram := [
  (.word (.one 26)),
  (.word (.sub 27 26 26)),
  (.word (.add 14 26 26)),
  (.word (.add 14 14 14)),
  (.word (.add 14 14 14)),
  (.word (.add 14 14 14)),
  (.word (.add 14 14 14)),
  (.word (.add 14 14 14)),
  (.word (.add 14 14 14)),
  (.word (.add 14 14 128)),
  (.word (.add 14 14 26)),
  (.word (.load 18 14)),
  (.word (.add 14 14 26)),
  (.word (.load 17 14)),
  (.length 16 13),
  (.word (.add 25 17 27)),
  (.word (.store 25 26)),
  (.word (.add 25 25 26)),
  (.word (.store 25 13)),
  (.word (.add 25 25 26)),
  (.word (.store 25 27)),
  (.word (.add 25 25 26)),
  (.word (.store 25 16)),
  (.word (.add 25 25 26)),
  (.word (.store 25 27)),
  (.word (.add 25 25 26)),
  (.word (.add 20 25 27)),
  (.word (.sub 19 26 26)),
  (.word (.sub 21 26 26)),
  (.word (.jmp dst))]
theorem preamble_ok (C : Corpus) (code : At P b (preamble dst)) (pc : x0.pc = b)
    (ha : 128 ≤ a) (hroom : a+5 < 2^w) (haddr : 130+n < 2^w) (hlen : (wordAt C h).length < 2^w)
    (q0 : Reg x0 (13) (h))
    (q1 : Reg x0 (128) (n))
    (q2 : Reg x0 (129+n) (m))
    (q3 : Reg x0 (130+n) (a))
    : ∃ y, Block P C x0 y 30 ∧ y.pc = dst ∧
      Reg y (17) (a) ∧
      Reg y (18) (m) ∧
      Reg y (19) (0) ∧
      Reg y (20) (a+5) ∧
      Reg y (21) (0) ∧
      Reg y (25) (a+5) ∧
      Reg y (26) (1) ∧
      Reg y (27) (0) ∧
      Reg y (a+0) (1) ∧
      Reg y (a+1) (h) ∧
      Reg y (a+2) (0) ∧
      Reg y (a+3) ((wordAt C h).length) ∧
      Reg y (a+4) (0) ∧
      ∀ i ≥ 128, (i < a ∨ a+5 ≤ i) → y.mem i = x0.mem i := by
  have h0 : P[x0.pc]? = some (.word (.one 26)) := by
    rw [pc]; exact code 0 (by change 0 < 30; decide)
  obtain ⟨x1,z1,e1,v1,f1⟩ := put_one C h0  (by omega)
  have p1 : x1.pc = b + 1 := by rw [e1,pc]
  have u1 : Reg x1 (26) (1) := by
    convert v1 using 1 <;> omega
  have h1 : P[x1.pc]? = some (.word (.sub 27 26 26)) := by
    rw [p1]; exact code 1 (by change 1 < 30; decide)
  obtain ⟨x2,z2,e2,v2,f2⟩ := put_zero C h1 
  have p2 : x2.pc = b + 2 := by rw [e2,p1]
  have u2 : Reg x2 (27) (0) := by
    convert v2 using 1 <;> omega
  have h2 : P[x2.pc]? = some (.word (.add 14 26 26)) := by
    rw [p2]; exact code 2 (by change 2 < 30; decide)
  have r1 : Reg x2 (26) (1) := by
    unfold Reg; rw [f2 _ (by omega)]; exact u1
  obtain ⟨x3,z3,e3,v3,f3⟩ := put_add C h2 r1 r1 (by omega)
  have p3 : x3.pc = b + 3 := by rw [e3,p2]
  have u3 : Reg x3 (14) (2) := by
    convert v3 using 1 <;> omega
  have h3 : P[x3.pc]? = some (.word (.add 14 14 14)) := by
    rw [p3]; exact code 3 (by change 3 < 30; decide)
  obtain ⟨x4,z4,e4,v4,f4⟩ := put_add C h3 u3 u3 (by omega)
  have p4 : x4.pc = b + 4 := by rw [e4,p3]
  have u4 : Reg x4 (14) (4) := by
    convert v4 using 1 <;> omega
  have h4 : P[x4.pc]? = some (.word (.add 14 14 14)) := by
    rw [p4]; exact code 4 (by change 4 < 30; decide)
  obtain ⟨x5,z5,e5,v5,f5⟩ := put_add C h4 u4 u4 (by omega)
  have p5 : x5.pc = b + 5 := by rw [e5,p4]
  have u5 : Reg x5 (14) (8) := by
    convert v5 using 1 <;> omega
  have h5 : P[x5.pc]? = some (.word (.add 14 14 14)) := by
    rw [p5]; exact code 5 (by change 5 < 30; decide)
  obtain ⟨x6,z6,e6,v6,f6⟩ := put_add C h5 u5 u5 (by omega)
  have p6 : x6.pc = b + 6 := by rw [e6,p5]
  have u6 : Reg x6 (14) (16) := by
    convert v6 using 1 <;> omega
  have h6 : P[x6.pc]? = some (.word (.add 14 14 14)) := by
    rw [p6]; exact code 6 (by change 6 < 30; decide)
  obtain ⟨x7,z7,e7,v7,f7⟩ := put_add C h6 u6 u6 (by omega)
  have p7 : x7.pc = b + 7 := by rw [e7,p6]
  have u7 : Reg x7 (14) (32) := by
    convert v7 using 1 <;> omega
  have h7 : P[x7.pc]? = some (.word (.add 14 14 14)) := by
    rw [p7]; exact code 7 (by change 7 < 30; decide)
  obtain ⟨x8,z8,e8,v8,f8⟩ := put_add C h7 u7 u7 (by omega)
  have p8 : x8.pc = b + 8 := by rw [e8,p7]
  have u8 : Reg x8 (14) (64) := by
    convert v8 using 1 <;> omega
  have h8 : P[x8.pc]? = some (.word (.add 14 14 14)) := by
    rw [p8]; exact code 8 (by change 8 < 30; decide)
  obtain ⟨x9,z9,e9,v9,f9⟩ := put_add C h8 u8 u8 (by omega)
  have p9 : x9.pc = b + 9 := by rw [e9,p8]
  have u9 : Reg x9 (14) (128) := by
    convert v9 using 1 <;> omega
  have h9 : P[x9.pc]? = some (.word (.add 14 14 128)) := by
    rw [p9]; exact code 9 (by change 9 < 30; decide)
  have r2 : Reg x9 (128) (n) := by
    unfold Reg; rw [f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]; exact q1
  obtain ⟨x10,z10,e10,v10,f10⟩ := put_add C h9 u9 r2 (by omega)
  have p10 : x10.pc = b + 10 := by rw [e10,p9]
  have u10 : Reg x10 (14) (128+n) := by
    convert v10 using 1 <;> omega
  have h10 : P[x10.pc]? = some (.word (.add 14 14 26)) := by
    rw [p10]; exact code 10 (by change 10 < 30; decide)
  have r3 : Reg x10 (26) (1) := by
    unfold Reg; rw [f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega)]; exact r1
  obtain ⟨x11,z11,e11,v11,f11⟩ := put_add C h10 u10 r3 (by omega)
  have p11 : x11.pc = b + 11 := by rw [e11,p10]
  have u11 : Reg x11 (14) (129+n) := by
    convert v11 using 1 <;> omega
  have h11 : P[x11.pc]? = some (.word (.load 18 14)) := by
    rw [p11]; exact code 11 (by change 11 < 30; decide)
  have r4 : Reg x11 (129+n) (m) := by
    unfold Reg; rw [f11 _ (by omega), f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]; exact q2
  obtain ⟨x12,z12,e12,v12,f12⟩ := put_load C h11 u11 r4
  have p12 : x12.pc = b + 12 := by rw [e12,p11]
  have u12 : Reg x12 (18) (m) := by
    convert v12 using 1 <;> omega
  have h12 : P[x12.pc]? = some (.word (.add 14 14 26)) := by
    rw [p12]; exact code 12 (by change 12 < 30; decide)
  have r5 : Reg x12 (14) (129+n) := by
    unfold Reg; rw [f12 _ (by omega)]; exact u11
  have r6 : Reg x12 (26) (1) := by
    unfold Reg; rw [f12 _ (by omega), f11 _ (by omega)]; exact r3
  obtain ⟨x13,z13,e13,v13,f13⟩ := put_add C h12 r5 r6 (by omega)
  have p13 : x13.pc = b + 13 := by rw [e13,p12]
  have u13 : Reg x13 (14) (130+n) := by
    convert v13 using 1 <;> omega
  have h13 : P[x13.pc]? = some (.word (.load 17 14)) := by
    rw [p13]; exact code 13 (by change 13 < 30; decide)
  have r7 : Reg x13 (130+n) (a) := by
    unfold Reg; rw [f13 _ (by omega), f12 _ (by omega), f11 _ (by omega), f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]; exact q3
  obtain ⟨x14,z14,e14,v14,f14⟩ := put_load C h13 u13 r7
  have p14 : x14.pc = b + 14 := by rw [e14,p13]
  have u14 : Reg x14 (17) (a) := by
    convert v14 using 1 <;> omega
  have h14 : P[x14.pc]? = some (.length 16 13) := by
    rw [p14]; exact code 14 (by change 14 < 30; decide)
  have r8 : Reg x14 (13) (h) := by
    unfold Reg; rw [f14 _ (by omega), f13 _ (by omega), f12 _ (by omega), f11 _ (by omega), f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]; exact q0
  obtain ⟨x15,z15,e15,v15,f15⟩ := put_length C h14 r8 hlen
  have p15 : x15.pc = b + 15 := by rw [e15,p14]
  have u15 : Reg x15 (16) ((wordAt C h).length) := by
    convert v15 using 1 <;> omega
  have h15 : P[x15.pc]? = some (.word (.add 25 17 27)) := by
    rw [p15]; exact code 15 (by change 15 < 30; decide)
  have r9 : Reg x15 (17) (a) := by
    unfold Reg; rw [f15 _ (by omega)]; exact u14
  have r10 : Reg x15 (27) (0) := by
    unfold Reg; rw [f15 _ (by omega), f14 _ (by omega), f13 _ (by omega), f12 _ (by omega), f11 _ (by omega), f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega)]; exact u2
  obtain ⟨x16,z16,e16,v16,f16⟩ := put_add C h15 r9 r10 (by omega)
  have p16 : x16.pc = b + 16 := by rw [e16,p15]
  have u16 : Reg x16 (25) (a) := by
    convert v16 using 1 <;> omega
  have h16 : P[x16.pc]? = some (.word (.store 25 26)) := by
    rw [p16]; exact code 16 (by change 16 < 30; decide)
  have r11 : Reg x16 (26) (1) := by
    unfold Reg; rw [f16 _ (by omega), f15 _ (by omega), f14 _ (by omega), f13 _ (by omega)]; exact r6
  obtain ⟨x17,z17,e17,v17,f17⟩ := put_store C h16 u16 r11
  have p17 : x17.pc = b + 17 := by rw [e17,p16]
  have u17 : Reg x17 (a+0) (1) := by
    convert v17 using 1 <;> omega
  have h17 : P[x17.pc]? = some (.word (.add 25 25 26)) := by
    rw [p17]; exact code 17 (by change 17 < 30; decide)
  have r12 : Reg x17 (25) (a) := by
    unfold Reg; rw [f17 _ (by omega)]; exact u16
  have r13 : Reg x17 (26) (1) := by
    unfold Reg; rw [f17 _ (by omega)]; exact r11
  obtain ⟨x18,z18,e18,v18,f18⟩ := put_add C h17 r12 r13 (by omega)
  have p18 : x18.pc = b + 18 := by rw [e18,p17]
  have u18 : Reg x18 (25) (a+1) := by
    convert v18 using 1 <;> omega
  have h18 : P[x18.pc]? = some (.word (.store 25 13)) := by
    rw [p18]; exact code 18 (by change 18 < 30; decide)
  have r14 : Reg x18 (13) (h) := by
    unfold Reg; rw [f18 _ (by omega), f17 _ (by omega), f16 _ (by omega), f15 _ (by omega)]; exact r8
  obtain ⟨x19,z19,e19,v19,f19⟩ := put_store C h18 u18 r14
  have p19 : x19.pc = b + 19 := by rw [e19,p18]
  have u19 : Reg x19 (a+1) (h) := by
    convert v19 using 1 <;> omega
  have h19 : P[x19.pc]? = some (.word (.add 25 25 26)) := by
    rw [p19]; exact code 19 (by change 19 < 30; decide)
  have r15 : Reg x19 (25) (a+1) := by
    unfold Reg; rw [f19 _ (by omega)]; exact u18
  have r16 : Reg x19 (26) (1) := by
    unfold Reg; rw [f19 _ (by omega), f18 _ (by omega)]; exact r13
  obtain ⟨x20,z20,e20,v20,f20⟩ := put_add C h19 r15 r16 (by omega)
  have p20 : x20.pc = b + 20 := by rw [e20,p19]
  have u20 : Reg x20 (25) (a+2) := by
    convert v20 using 1 <;> omega
  have h20 : P[x20.pc]? = some (.word (.store 25 27)) := by
    rw [p20]; exact code 20 (by change 20 < 30; decide)
  have r17 : Reg x20 (27) (0) := by
    unfold Reg; rw [f20 _ (by omega), f19 _ (by omega), f18 _ (by omega), f17 _ (by omega), f16 _ (by omega)]; exact r10
  obtain ⟨x21,z21,e21,v21,f21⟩ := put_store C h20 u20 r17
  have p21 : x21.pc = b + 21 := by rw [e21,p20]
  have u21 : Reg x21 (a+2) (0) := by
    convert v21 using 1 <;> omega
  have h21 : P[x21.pc]? = some (.word (.add 25 25 26)) := by
    rw [p21]; exact code 21 (by change 21 < 30; decide)
  have r18 : Reg x21 (25) (a+2) := by
    unfold Reg; rw [f21 _ (by omega)]; exact u20
  have r19 : Reg x21 (26) (1) := by
    unfold Reg; rw [f21 _ (by omega), f20 _ (by omega)]; exact r16
  obtain ⟨x22,z22,e22,v22,f22⟩ := put_add C h21 r18 r19 (by omega)
  have p22 : x22.pc = b + 22 := by rw [e22,p21]
  have u22 : Reg x22 (25) (a+3) := by
    convert v22 using 1 <;> omega
  have h22 : P[x22.pc]? = some (.word (.store 25 16)) := by
    rw [p22]; exact code 22 (by change 22 < 30; decide)
  have r20 : Reg x22 (16) ((wordAt C h).length) := by
    unfold Reg; rw [f22 _ (by omega), f21 _ (by omega), f20 _ (by omega), f19 _ (by omega), f18 _ (by omega), f17 _ (by omega), f16 _ (by omega)]; exact u15
  obtain ⟨x23,z23,e23,v23,f23⟩ := put_store C h22 u22 r20
  have p23 : x23.pc = b + 23 := by rw [e23,p22]
  have u23 : Reg x23 (a+3) ((wordAt C h).length) := by
    convert v23 using 1 <;> omega
  have h23 : P[x23.pc]? = some (.word (.add 25 25 26)) := by
    rw [p23]; exact code 23 (by change 23 < 30; decide)
  have r21 : Reg x23 (25) (a+3) := by
    unfold Reg; rw [f23 _ (by omega)]; exact u22
  have r22 : Reg x23 (26) (1) := by
    unfold Reg; rw [f23 _ (by omega), f22 _ (by omega)]; exact r19
  obtain ⟨x24,z24,e24,v24,f24⟩ := put_add C h23 r21 r22 (by omega)
  have p24 : x24.pc = b + 24 := by rw [e24,p23]
  have u24 : Reg x24 (25) (a+4) := by
    convert v24 using 1 <;> omega
  have h24 : P[x24.pc]? = some (.word (.store 25 27)) := by
    rw [p24]; exact code 24 (by change 24 < 30; decide)
  have r23 : Reg x24 (27) (0) := by
    unfold Reg; rw [f24 _ (by omega), f23 _ (by omega), f22 _ (by omega), f21 _ (by omega)]; exact r17
  obtain ⟨x25,z25,e25,v25,f25⟩ := put_store C h24 u24 r23
  have p25 : x25.pc = b + 25 := by rw [e25,p24]
  have u25 : Reg x25 (a+4) (0) := by
    convert v25 using 1 <;> omega
  have h25 : P[x25.pc]? = some (.word (.add 25 25 26)) := by
    rw [p25]; exact code 25 (by change 25 < 30; decide)
  have r24 : Reg x25 (25) (a+4) := by
    unfold Reg; rw [f25 _ (by omega)]; exact u24
  have r25 : Reg x25 (26) (1) := by
    unfold Reg; rw [f25 _ (by omega), f24 _ (by omega)]; exact r22
  obtain ⟨x26,z26,e26,v26,f26⟩ := put_add C h25 r24 r25 (by omega)
  have p26 : x26.pc = b + 26 := by rw [e26,p25]
  have u26 : Reg x26 (25) (a+5) := by
    convert v26 using 1 <;> omega
  have h26 : P[x26.pc]? = some (.word (.add 20 25 27)) := by
    rw [p26]; exact code 26 (by change 26 < 30; decide)
  have r26 : Reg x26 (27) (0) := by
    unfold Reg; rw [f26 _ (by omega), f25 _ (by omega)]; exact r23
  obtain ⟨x27,z27,e27,v27,f27⟩ := put_add C h26 u26 r26 (by omega)
  have p27 : x27.pc = b + 27 := by rw [e27,p26]
  have u27 : Reg x27 (20) (a+5) := by
    convert v27 using 1 <;> omega
  have h27 : P[x27.pc]? = some (.word (.sub 19 26 26)) := by
    rw [p27]; exact code 27 (by change 27 < 30; decide)
  obtain ⟨x28,z28,e28,v28,f28⟩ := put_zero C h27 
  have p28 : x28.pc = b + 28 := by rw [e28,p27]
  have u28 : Reg x28 (19) (0) := by
    convert v28 using 1 <;> omega
  have h28 : P[x28.pc]? = some (.word (.sub 21 26 26)) := by
    rw [p28]; exact code 28 (by change 28 < 30; decide)
  obtain ⟨x29,z29,e29,v29,f29⟩ := put_zero C h28 
  have p29 : x29.pc = b + 29 := by rw [e29,p28]
  have u29 : Reg x29 (21) (0) := by
    convert v29 using 1 <;> omega
  have h29 : P[x29.pc]? = some (.word (.jmp dst)) := by
    rw [p29]; exact code 29 (by change 29 < 30; decide)
  have finish := goto C h29
  have r27 : Reg x29 (17) (a) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega), f25 _ (by omega), f24 _ (by omega), f23 _ (by omega), f22 _ (by omega), f21 _ (by omega), f20 _ (by omega), f19 _ (by omega), f18 _ (by omega), f17 _ (by omega), f16 _ (by omega)]; exact r9
  have r28 : Reg x29 (18) (m) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega), f25 _ (by omega), f24 _ (by omega), f23 _ (by omega), f22 _ (by omega), f21 _ (by omega), f20 _ (by omega), f19 _ (by omega), f18 _ (by omega), f17 _ (by omega), f16 _ (by omega), f15 _ (by omega), f14 _ (by omega), f13 _ (by omega)]; exact u12
  have r29 : Reg x29 (19) (0) := by
    unfold Reg; rw [f29 _ (by omega)]; exact u28
  have r30 : Reg x29 (20) (a+5) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega)]; exact u27
  have r31 : Reg x29 (25) (a+5) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega)]; exact u26
  have r32 : Reg x29 (26) (1) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega)]; exact r25
  have r33 : Reg x29 (27) (0) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega)]; exact r26
  have r34 : Reg x29 (a+0) (1) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega), f25 _ (by omega), f24 _ (by omega), f23 _ (by omega), f22 _ (by omega), f21 _ (by omega), f20 _ (by omega), f19 _ (by omega), f18 _ (by omega)]; exact u17
  have r35 : Reg x29 (a+1) (h) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega), f25 _ (by omega), f24 _ (by omega), f23 _ (by omega), f22 _ (by omega), f21 _ (by omega), f20 _ (by omega)]; exact u19
  have r36 : Reg x29 (a+2) (0) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega), f25 _ (by omega), f24 _ (by omega), f23 _ (by omega), f22 _ (by omega)]; exact u21
  have r37 : Reg x29 (a+3) ((wordAt C h).length) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega), f25 _ (by omega), f24 _ (by omega)]; exact u23
  have r38 : Reg x29 (a+4) (0) := by
    unfold Reg; rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega)]; exact u25
  refine ⟨_, ((((((((((((((((((((((((((((z1.chain z2).chain z3).chain z4).chain z5).chain z6).chain z7).chain z8).chain z9).chain z10).chain z11).chain z12).chain z13).chain z14).chain z15).chain z16).chain z17).chain z18).chain z19).chain z20).chain z21).chain z22).chain z23).chain z24).chain z25).chain z26).chain z27).chain z28).chain z29).chain finish, rfl, r27, r28, r29, r30, u29, r31, r32, r33, r34, r35, r36, r37, r38, ?_⟩
  intro i hi hdis
  change x29.mem i = x0.mem i
  rw [f29 _ (by omega), f28 _ (by omega), f27 _ (by omega), f26 _ (by omega), f25 _ (by omega), f24 _ (by omega), f23 _ (by omega), f22 _ (by omega), f21 _ (by omega), f20 _ (by omega), f19 _ (by omega), f18 _ (by omega), f17 _ (by omega), f16 _ (by omega), f15 _ (by omega), f14 _ (by omega), f13 _ (by omega), f12 _ (by omega), f11 _ (by omega), f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]
def cleanup (dst : ℕ) : OracleProgram := [
  (.word (.sub 25 25 26)),
  (.word (.store 25 27)),
  (.word (.sub 25 25 26)),
  (.word (.store 25 27)),
  (.word (.sub 25 25 26)),
  (.word (.store 25 27)),
  (.word (.sub 25 25 26)),
  (.word (.store 25 27)),
  (.word (.sub 25 25 26)),
  (.word (.store 25 27)),
  (.word (.jmp dst))]
theorem cleanup_ok (C : Corpus) (code : At P b (cleanup dst)) (pc : x0.pc = b)
    (ha : 128 ≤ a)
    (q0 : Reg x0 (25) (a+5))
    (q1 : Reg x0 (26) (1))
    (q2 : Reg x0 (27) (0))
    : ∃ y, Block P C x0 y 11 ∧ y.pc = dst ∧
      Reg y (a+0) (0) ∧
      Reg y (a+1) (0) ∧
      Reg y (a+2) (0) ∧
      Reg y (a+3) (0) ∧
      Reg y (a+4) (0) ∧
      ∀ i ≥ 128, (i < a ∨ a+5 ≤ i) → y.mem i = x0.mem i := by
  have h0 : P[x0.pc]? = some (.word (.sub 25 25 26)) := by
    rw [pc]; exact code 0 (by change 0 < 11; decide)
  obtain ⟨x1,z1,e1,v1,f1⟩ := put_sub C h0 q0 q1 (by omega)
  have p1 : x1.pc = b + 1 := by rw [e1,pc]
  have u1 : Reg x1 (25) (a+4) := by
    convert v1 using 1 <;> omega
  have h1 : P[x1.pc]? = some (.word (.store 25 27)) := by
    rw [p1]; exact code 1 (by change 1 < 11; decide)
  have r1 : Reg x1 (27) (0) := by
    unfold Reg; rw [f1 _ (by omega)]; exact q2
  obtain ⟨x2,z2,e2,v2,f2⟩ := put_store C h1 u1 r1
  have p2 : x2.pc = b + 2 := by rw [e2,p1]
  have u2 : Reg x2 (a+4) (0) := by
    convert v2 using 1 <;> omega
  have h2 : P[x2.pc]? = some (.word (.sub 25 25 26)) := by
    rw [p2]; exact code 2 (by change 2 < 11; decide)
  have r2 : Reg x2 (25) (a+4) := by
    unfold Reg; rw [f2 _ (by omega)]; exact u1
  have r3 : Reg x2 (26) (1) := by
    unfold Reg; rw [f2 _ (by omega), f1 _ (by omega)]; exact q1
  obtain ⟨x3,z3,e3,v3,f3⟩ := put_sub C h2 r2 r3 (by omega)
  have p3 : x3.pc = b + 3 := by rw [e3,p2]
  have u3 : Reg x3 (25) (a+3) := by
    convert v3 using 1 <;> omega
  have h3 : P[x3.pc]? = some (.word (.store 25 27)) := by
    rw [p3]; exact code 3 (by change 3 < 11; decide)
  have r4 : Reg x3 (27) (0) := by
    unfold Reg; rw [f3 _ (by omega), f2 _ (by omega)]; exact r1
  obtain ⟨x4,z4,e4,v4,f4⟩ := put_store C h3 u3 r4
  have p4 : x4.pc = b + 4 := by rw [e4,p3]
  have u4 : Reg x4 (a+3) (0) := by
    convert v4 using 1 <;> omega
  have h4 : P[x4.pc]? = some (.word (.sub 25 25 26)) := by
    rw [p4]; exact code 4 (by change 4 < 11; decide)
  have r5 : Reg x4 (25) (a+3) := by
    unfold Reg; rw [f4 _ (by omega)]; exact u3
  have r6 : Reg x4 (26) (1) := by
    unfold Reg; rw [f4 _ (by omega), f3 _ (by omega)]; exact r3
  obtain ⟨x5,z5,e5,v5,f5⟩ := put_sub C h4 r5 r6 (by omega)
  have p5 : x5.pc = b + 5 := by rw [e5,p4]
  have u5 : Reg x5 (25) (a+2) := by
    convert v5 using 1 <;> omega
  have h5 : P[x5.pc]? = some (.word (.store 25 27)) := by
    rw [p5]; exact code 5 (by change 5 < 11; decide)
  have r7 : Reg x5 (27) (0) := by
    unfold Reg; rw [f5 _ (by omega), f4 _ (by omega)]; exact r4
  obtain ⟨x6,z6,e6,v6,f6⟩ := put_store C h5 u5 r7
  have p6 : x6.pc = b + 6 := by rw [e6,p5]
  have u6 : Reg x6 (a+2) (0) := by
    convert v6 using 1 <;> omega
  have h6 : P[x6.pc]? = some (.word (.sub 25 25 26)) := by
    rw [p6]; exact code 6 (by change 6 < 11; decide)
  have r8 : Reg x6 (25) (a+2) := by
    unfold Reg; rw [f6 _ (by omega)]; exact u5
  have r9 : Reg x6 (26) (1) := by
    unfold Reg; rw [f6 _ (by omega), f5 _ (by omega)]; exact r6
  obtain ⟨x7,z7,e7,v7,f7⟩ := put_sub C h6 r8 r9 (by omega)
  have p7 : x7.pc = b + 7 := by rw [e7,p6]
  have u7 : Reg x7 (25) (a+1) := by
    convert v7 using 1 <;> omega
  have h7 : P[x7.pc]? = some (.word (.store 25 27)) := by
    rw [p7]; exact code 7 (by change 7 < 11; decide)
  have r10 : Reg x7 (27) (0) := by
    unfold Reg; rw [f7 _ (by omega), f6 _ (by omega)]; exact r7
  obtain ⟨x8,z8,e8,v8,f8⟩ := put_store C h7 u7 r10
  have p8 : x8.pc = b + 8 := by rw [e8,p7]
  have u8 : Reg x8 (a+1) (0) := by
    convert v8 using 1 <;> omega
  have h8 : P[x8.pc]? = some (.word (.sub 25 25 26)) := by
    rw [p8]; exact code 8 (by change 8 < 11; decide)
  have r11 : Reg x8 (25) (a+1) := by
    unfold Reg; rw [f8 _ (by omega)]; exact u7
  have r12 : Reg x8 (26) (1) := by
    unfold Reg; rw [f8 _ (by omega), f7 _ (by omega)]; exact r9
  obtain ⟨x9,z9,e9,v9,f9⟩ := put_sub C h8 r11 r12 (by omega)
  have p9 : x9.pc = b + 9 := by rw [e9,p8]
  have u9 : Reg x9 (25) (a+0) := by
    convert v9 using 1 <;> omega
  have h9 : P[x9.pc]? = some (.word (.store 25 27)) := by
    rw [p9]; exact code 9 (by change 9 < 11; decide)
  have r13 : Reg x9 (27) (0) := by
    unfold Reg; rw [f9 _ (by omega), f8 _ (by omega)]; exact r10
  obtain ⟨x10,z10,e10,v10,f10⟩ := put_store C h9 u9 r13
  have p10 : x10.pc = b + 10 := by rw [e10,p9]
  have u10 : Reg x10 (a+0) (0) := by
    convert v10 using 1 <;> omega
  have h10 : P[x10.pc]? = some (.word (.jmp dst)) := by
    rw [p10]; exact code 10 (by change 10 < 11; decide)
  have finish := goto C h10
  have r14 : Reg x10 (a+1) (0) := by
    unfold Reg; rw [f10 _ (by omega), f9 _ (by omega)]; exact u8
  have r15 : Reg x10 (a+2) (0) := by
    unfold Reg; rw [f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega)]; exact u6
  have r16 : Reg x10 (a+3) (0) := by
    unfold Reg; rw [f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega)]; exact u4
  have r17 : Reg x10 (a+4) (0) := by
    unfold Reg; rw [f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega)]; exact u2
  refine ⟨_, (((((((((z1.chain z2).chain z3).chain z4).chain z5).chain z6).chain z7).chain z8).chain z9).chain z10).chain finish, rfl, u10, r14, r15, r16, r17, ?_⟩
  intro i hi hdis
  change x10.mem i = x0.mem i
  rw [f10 _ (by omega), f9 _ (by omega), f8 _ (by omega), f7 _ (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open Fast (labels intervalsFor query)
variable {w : ℕ}
def Meta (ready : Config w) (m a : ℕ) : Prop :=
  let n := (ready.mem 128).toNat
  Reg ready (129+n) m ∧ Reg ready (130+n) a ∧
  130+n < a ∧ a+5 < 2^w ∧ ∀ j, a ≤ j → j < a+5 → ready.mem j = 0
def Root (C : Corpus) (h : ℕ) (ready x : Config w) (m a : ℕ) : Prop :=
  Reg x 17 a ∧ Reg x 18 m ∧ Reg x 19 0 ∧ Reg x 20 (a+5) ∧ Reg x 21 0 ∧
  Reg x 25 (a+5) ∧ Reg x 26 1 ∧ x.mem 27 = 0 ∧
  Reg x a 1 ∧ Reg x (a+1) h ∧ Reg x (a+2) 0 ∧ Reg x (a+3) (wordAt C h).length ∧
  Reg x (a+4) 0 ∧ ∀ i ≥ 128, (i < a ∨ a+5 ≤ i) → x.mem i = ready.mem i
def Returns (x y : Config w) : Prop :=
  ∀ i, i = 25 ∨ i = 26 ∨ i = 27 ∨ 128 ≤ i → y.mem i = x.mem i
theorem as_zero {x : Config w} {r : ℕ} (h : Reg x r 0) : x.mem r = 0 := by
  apply BitVec.eq_of_toNat_eq
  simpa using (show (x.mem r).toNat = 0 from h)
theorem prepare {P : OracleProgram} {C : Corpus} {x ready : Config w} {h m a b dst : ℕ}
    (code : At P b (preamble dst)) (pc : x.pc = b)
    (hdr : Meta ready m a) (hlen : (wordAt C h).length < 2^w)
    (reg : Reg x 13 h) (frame : ∀ i ≥ 128, x.mem i = ready.mem i) :
    ∃ y, Block P C x y 30 ∧ y.pc = dst ∧ Root C h ready y m a := by
  obtain ⟨hm,ha,addr,room,_⟩ := hdr
  have load {r k : ℕ} (hr : 128 ≤ r) (hk : Reg ready r k) : Reg x r k := by
    unfold Reg; rw [frame r hr]; exact hk
  obtain ⟨y,blk,ret,h17,h18,h19,h20,h21,h25,h26,h27,p0,p1,p2,p3,p4,mem⟩ :=
    preamble_ok C code pc (by omega : 128 ≤ a) room
      (by omega : 130 + (ready.mem 128).toNat < 2^w) hlen reg
      (load le_rfl rfl) (load (by omega) hm) (load (by omega) ha)
  exact ⟨y,blk,ret,h17,h18,h19,h20,h21,h25,h26,as_zero h27,p0,p1,p2,p3,p4,
    fun i hi ho => (mem i hi ho).trans (frame i hi)⟩
theorem restore {P : OracleProgram} {C : Corpus} {x y ready : Config w} {h m a b dst : ℕ}
    (code : At P b (cleanup dst)) (pc : y.pc = b)
    (hdr : Meta ready m a) (root : Root C h ready x m a) (protectedHeap : Returns x y) :
    ∃ z, Block P C y z 11 ∧ z.pc = dst ∧ ∀ i ≥ 128, z.mem i = ready.mem i := by
  obtain ⟨_,_,addr,_,clean⟩ := hdr
  obtain ⟨_,_,_,_,_,h25,h26,h27,_,_,_,_,_,mem⟩ := root
  obtain ⟨z,blk,ret,p0,p1,p2,p3,p4,fr⟩ := cleanup_ok C code pc (by omega : 128 ≤ a)
    (by unfold Reg; rw [protectedHeap 25 (by simp)]; exact h25)
    (by unfold Reg; rw [protectedHeap 26 (by simp)]; exact h26)
    (by unfold Reg; rw [protectedHeap 27 (by simp),h27]; simp)
  refine ⟨z,blk,ret,?_⟩
  intro i hi
  by_cases off : i < a ∨ a+5 ≤ i
  · rw [fr i hi off,protectedHeap i (by omega),mem i hi off]
  rw [clean i (by omega) (by omega)]
  rcases (show i = a ∨ i = a+1 ∨ i = a+2 ∨ i = a+3 ∨ i = a+4 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · exact as_zero p0
  · exact as_zero p1
  · exact as_zero p2
  · exact as_zero p3
  · exact as_zero p4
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
theorem length_bound_real (edit : Bool) (k N : ℕ) (db : List Entry)
    (hn : db.length ≤ N) (hN : 2 ≤ N) (hk : k ≤ Nat.log 2 N) :
    ((labels edit k db).length : ℝ) ≤ PairedResources.F 105 (Real.logb 2 N) k * db.length := by
  have hF := s3b_bud_F 21 db.length N k hn hN hk
  norm_num at hF
  apply le_trans (Nat.cast_le.mpr (length_bound edit k db))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg _)
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open ErrataDivergence ErrataBuckets WeightedGroups GroupRouting MajorityReference EqualDepth ErrataCosts NextLetter S2 S2b StaticRank PairedStaticRectangles
theorem valid_layout (edit : Bool) (k N alphabet : ℕ) (corpus : Corpus) (db : Dictionary)
    (hN : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N alphabet corpus db) :
    let xs := entries corpus db
    let lab := labels edit k xs
    let F := PairedResources.F 105 (Real.logb 2 N) k
    (lab.length : ℝ) ≤ F * db.length ∧
    (∀ id ∈ lab, ∃ h, (id,h) ∈ db) ∧
    (∀ id, ((terminalRanks lab id).length : ℝ) ≤ F) ∧
    ∀ r p : Word, let t := query edit k (p,xs)
                  let out := intervalsFor edit k p xs
                  LayerOutput edit k r p corpus db lab out ∧
                  (out.length : ℝ) ≤ 2*F ∧ (t.work : ℝ) ≤ F ∧ (t.calls : ℝ) ≤ 7*F :=
  DynApproxIdx.Main.static_errata_fast_layout.2.2 edit k N alphabet corpus db hN hk hv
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
abbrev Image := (N alphabet k : ℕ) → Bool → Corpus → Dictionary → {w : ℕ} → Config w → Prop
def Build (P : OracleProgram) (R d b e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    let init := initConfig w (buildInput N k edit db)
    ∃ t : ℕ, let ready := run P C init t
      Silent P C init t ∧ ready.pc = R ∧ ready.input = [] ∧ ready.output = [] ∧
      (t : ℝ) ≤ ((db.length : ℝ)+1) * b * unit N k e ∧
      terminalTable ready = labels edit k (entries C db) ∧ I N a k edit C db ready
def Traverse (P : OracleProgram) (R rg d s e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ ready : Config w, I N a k edit C db ready →
    ∀ h < C.size, ∀ x : Config w, x.pc = R+1 → x.input = [] → (x.mem rg).toNat = h →
    (∀ j ≥ 128, x.mem j = ready.mem j) →
    let xs := entries C db
    let p := wordAt C h
    ∃ u : ℕ, let z := run P C x u
      Silent P C x u ∧ u ≤ s * (1 + (query edit k (p,xs)).calls) * (Nat.log 2 N + 1)^e ∧
      z.pc = R ∧ z.input = [] ∧ z.output = x.output ++ encode (intervalsFor edit k p xs) ∧
      ∀ j ≥ 128, z.mem j = ready.mem j
theorem layer_of_fast (P : OracleProgram) (R rg d b s e : ℕ) (I : Image)
    (hd : 1 ≤ d) (hr : P[R]? = some (.word (.read rg))) (hlow : rg < 128)
    (build : Build P R d b e I) (search : Traverse P R rg d s e I) :
    LayerProgram P 105 (factor b s e) e d := by
  apply layerProgram_of_build_body P 105 (factor b s e) e d R rg
    (by norm_num) (by unfold factor; positivity) hd hr hlow
  intro N a k edit C db hn hk hv w hw L B S init
  obtain ⟨t, silent, pc, inp, out, time, table, image⟩ :=
    build N a k edit C db hn hk hv w hw
  let ready := run P C init t
  have atReady : usedCells ready ≤ t := build_growth _ _ _ _ _
  have empty : (0 : ℝ) ≤ 8*s * unit N k e :=
    mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 1).trans (unit_one hn hk e))
  have bound : (t : ℝ) + 128 + (0 : ℕ) + 1 ≤ ((db.length : ℝ)+1) * B :=
    (total_time hn hk b s e db.length t 0 time (by simpa using empty)).1
  have slack : (t : ℝ) + 128 ≤ S := by
    unfold S; push_cast; linarith
  have small : (t : ℝ) ≤ S := by linarith
  obtain ⟨_,origin,rank,correct⟩ := Fast.valid_layout edit k N a C db hn hk hv
  have inter : 2 * F 105 (Real.logb 2 N) k ≤ B := interval_le hn hk b s e
  refine ⟨t,silent,pc,inp,small,?_,out,?_,?_,⟨t,atReady,slack⟩,[],?_⟩
  · intro j hj
    exact leReal_of_le_nat (build_growth P C _ w j) ((Nat.cast_le.mpr hj).trans small)
  · rw [table]; exact origin
  · rw [table]; intro id
    exact (rank id).trans (by linarith [growth_one hn hk])
  · intro h hh x hpc hin hreg hm
    obtain ⟨u,quiet,steps,hret,hinput,hout,hframe⟩ :=
      search N a k edit C db hn hk hv w hw ready image h hh x hpc hin hreg hm
    obtain ⟨output,len,_,calls⟩ := correct [] (wordAt C h)
    obtain ⟨peak,queryTime⟩ := total_time hn hk b s e db.length t u time
      (call_time hn hk s e calls steps)
    refine ⟨u,intervalsFor edit k (wordAt C h) (entries C db),quiet,?_,len.trans inter,?_,
      hret,hinput,hout,hframe,?_⟩
    · push_cast; exact queryTime
    · intro j hj
      apply leReal_of_le_nat (query_growth P C x ready t j atReady hm)
      change (((t+128+j : ℕ) : ℝ)) ≤ ((db.length+1 : ℕ) : ℝ) * budget N k b s e
      push_cast
      linarith [show (j : ℝ) ≤ u by exact_mod_cast hj]
    · rw [table]; exact output
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open Fast (labels intervalsFor query)
variable {w : ℕ}
def Extended (I : Image) : Image :=
  fun N a k ed C db {_} ready => I N a k ed C db ready ∧ ∃ m p, Meta ready m p
def Kernel (P : OracleProgram) (entry leave d s e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ ready : Config w, I N a k edit C db ready →
    ∀ h < C.size, ∀ m p, Meta ready m p →
    ∀ x : Config w, x.pc = entry → Root C h ready x m p →
    let xs := entries C db
    let q := wordAt C h
    ∃ t ≤ s * (1 + (query edit k (q,xs)).calls) * (Nat.log 2 N + 1)^e,
      let y := run P C x t
      Silent P C x t ∧ y.pc = leave ∧ y.input = x.input ∧
      y.output = x.output ++ encode (intervalsFor edit k q xs) ∧ Returns x y
theorem wrapper_cost (s q N e : ℕ) :
    30 + s * (1 + q) * (Nat.log 2 N + 1)^e + 11 ≤
      (s + 41) * (1 + q) * (Nat.log 2 N + 1)^e := by
  have h : 1 ≤ (1 + q) * (Nat.log 2 N + 1)^e := Nat.succ_le_of_lt (by positivity)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 41]
  omega
theorem of_kernel (P : OracleProgram) (R entry leave d s e : ℕ) (I : Image)
    (hd : 1 ≤ d) (inCode : At P (R+1) (preamble entry)) (outCode : At P leave (cleanup R))
    (search : Kernel P entry leave d s e I) :
    Traverse P R 13 d (s+41) e (Extended I) := by
  intro N a k edit C db hn hk hv w hw ready hready h hh x pc inp reg mem xs p
  obtain ⟨image,m,pointer,hmeta⟩ := hready
  have len := (wordAt_length_le hv h).trans_lt (show N < 2^w by
    have := width_fit (a := a) (N := N) hd hw
    omega)
  obtain ⟨y,pre,ey,root⟩ := prepare inCode pc hmeta len reg mem
  obtain ⟨t,cost,silent,ret,input,output,back⟩ :=
    search N a k edit C db hn hk hv w hw ready image h hh m pointer hmeta y ey root
  obtain ⟨z,post,ep,frame⟩ := restore outCode ret hmeta root back
  have run1 : run P C x (30+t) = run P C y t := by rw [Nat.add_comm,run_add,pre.1]
  have run2 : run P C x (30+t+11) = z := by rw [Nat.add_comm,run_add,run1,post.1]
  have sil1 : Silent P C x (30+t) := pre.2.1.add (by rw [pre.1];exact silent)
  have sil2 : Silent P C x (30+t+11) := sil1.add (by rw [run1];exact post.2.1)
  refine ⟨30+t+11,sil2,?_,?_⟩
  · apply le_trans _ (wrapper_cost _ _ _ _)
    exact Nat.add_le_add_right (Nat.add_le_add_left cost _) _
  · rw [run2]
    exact ⟨ep,post.2.2.1.trans (input.trans (pre.2.2.1.trans inp)),
      by rw [post.2.2.2,output,pre.2.2.2],frame⟩
theorem layer_of_kernel (P : OracleProgram) (R entry leave d b s e : ℕ) (I : Image)
    (hd : 1 ≤ d) (read : P[R]? = some (.word (.read 13)))
    (inCode : At P (R+1) (preamble entry)) (outCode : At P leave (cleanup R))
    (build : Build P R d b e (Extended I)) (search : Kernel P entry leave d s e I) :
    LayerProgram P 105 (factor b (s+41) e) e d :=
  layer_of_fast P R 13 d b (s+41) e (Extended I) hd read (by decide) build
    (of_kernel P R entry leave d s e I hd inCode outCode search)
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
open Dispatch (Stack Task assigned Protected Runs)
def Clean (N : ℕ) (ready : Config w) (p : ℕ) :=
  limit p N < 2^(w-1) ∧ ∀ i, p+5 ≤ i → i < limit p N → ready.mem i = 0
def Stock (I : Image) : Image :=
  fun N a k ed C db {_} ready => I N a k ed C db ready ∧
    ∀ m p, Meta ready m p → Clean N ready p
def rootTask (w p m : ℕ) : Task w := ⟨BitVec.ofNat w p, BitVec.ofNat w m, 0⟩
theorem root_stack {N m p h : ℕ} {C : Corpus} {ready x : Config w}
    (hdr : Meta ready m p) (clear : Clean N ready p) (root : Root C h ready x m p) :
    Stack x (p+5) (limit p N) (p+5) ∧ assigned (rootTask w p m) x 0 := by
  have r := hdr
  obtain ⟨_,_,addr,room,_⟩ := r
  obtain ⟨ptr,table,zero,sp,idx,base,one,null,_,_,_,_,_,frame⟩ := root
  have pw : 1 ≤ w := by
    by_contra! bad
    rw [show w = 0 by omega,pow_zero] at room
    omega
  refine ⟨⟨⟨by omega,by unfold limit;omega,clear.1,pw⟩,le_rfl,by unfold limit; omega,
    sp,base,one,null,?_⟩,?_,?_,as_zero zero,idx⟩
  · intro j lo hi; rw [frame j (by omega) (Or.inr lo),clear.2 j lo hi]
  · unfold Reg at ptr
    change x.mem 17 = BitVec.ofNat w p
    rw [←ptr]; simp
  · unfold Reg at table
    change x.mem 18 = BitVec.ofNat w m
    rw [←table]; simp
def Driver (P : OracleProgram) (entry leave d s e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ ready : Config w, I N a k edit C db ready →
    ∀ h < C.size, ∀ m p, Meta ready m p →
    ∀ x : Config w, x.pc = entry → Root C h ready x m p →
    Stack x (p+5) (limit p N) (p+5) → assigned (rootTask w p m) x 0 →
    let xs := entries C db
    let q := wordAt C h
    ∃ y, Runs P C x y ((3 * (s * (Nat.log 2 N + 1)^e) + 30) * (1+(query edit k (q,xs)).calls))
      (encode (intervalsFor edit k q xs)) ∧ y.pc = leave ∧ Protected [] x y
theorem driver_kernel (P : OracleProgram) (entry leave d s e : ℕ) (I : Image)
    (driver : Driver P entry leave d s e I) :
    Kernel P entry leave d (3*s+30) e (Stock I) := by
  intro N a k edit C db hn hk hv w hw ready loaded h hh m p hdr x pc root xs q
  obtain ⟨stack,task⟩ := root_stack hdr (loaded.2 m p hdr) root
  obtain ⟨y,⟨t,cost,ev,quiet,stream,out⟩,ret,frame⟩ :=
    driver N a k edit C db hn hk hv w hw ready loaded.1 h hh m p hdr x pc root stack task
  refine ⟨t,cost.trans ?_,quiet,?_⟩
  · have lower : 1 ≤ (Nat.log 2 N+1)^e := Nat.succ_le_of_lt (by positivity)
    rw [Nat.mul_right_comm (3*s+30)]
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul,Nat.mul_assoc];omega
  · have input := (stream t le_rfl).1
    rw [ev] at input ⊢
    exact ⟨ret,input,out,fun i hi => frame i (Or.inr (Or.inr hi))⟩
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
theorem low_room {N a k w : ℕ} (edit : Bool) {C : Corpus} {db : Dictionary}
    (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db)
    (hw : 20 * Nat.clog 2 (N+a+3) ≤ w) :
    let n := (labels edit k (entries C db)).length
    limit (131+n) N < base w ∧ base w < 2^(w-1) ∧
      limit (base w + 7*db.length+1) N < 2^(w-1) := by
  intro n
  let e := Nat.clog 2 (N+a+3)
  have hscale : N+a+3 ≤ 2^e := Nat.le_pow_clog (by decide) _
  have he : 1 ≤ e := by
    by_contra h
    rw [show e = 0 by omega] at hscale
    simp at hscale
  have loglt : Nat.log 2 N < e := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have count : (entries C db).length = db.length := List.length_map _
  have rows := hv.2.2.2.1
  have hd : depth (entries C db).length ≤ e := by
    unfold depth; rw [count]
    exact Nat.succ_le_of_lt ((Nat.log_mono_right (b:=2) rows).trans_lt loglt)
  have cap : n ≤ 2^(10*e) := by
    have hh := (length_bound edit k (entries C db)).trans
      (Nat.mul_le_mul (envelope hd (hk.trans loglt.le)) (show (entries C db).length ≤ 2^e by omega))
    rw [← Nat.pow_add,show 9*e+e = 10*e by omega] at hh
    exact hh
  change 20*e ≤ w at hw
  have roomy : 2^(10*e+8) ≤ base w := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 10*e+8 ≤ w-2 by omega)
  rw [Nat.pow_add] at roomy
  have hN' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e ≤ 10*e by omega)
  have logN := Nat.log_le_self 2 N
  have half : 2^(w-1) = 2 * base w := by
    unfold base
    rw [show w-1=w-2+1 by omega,pow_succ,Nat.mul_comm]
  unfold limit
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex
namespace Assembly
open DynBrooks (Config)
open Native
open Fast (labels)
open DynApproxIdx.Main.StaticErrataOracleIndex.Build (Initial Span initial initial_run)
def Construct (P : OracleProgram) (start R d b e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ y : Config w, Initial N k edit C db start y →
    ∃ t : ℕ, ∃ z : Config w, Span P C y z t ∧ z.pc = R ∧ z.input = [] ∧
      (t : ℝ) ≤ ((db.length : ℝ)+1) * b * unit N k e ∧
      terminalTable z = labels edit k (entries C db) ∧ Extended I N a k edit C db z
theorem input_cost {N k n t : ℕ} (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (b e : ℕ)
    (time : (t : ℝ) ≤ ((n : ℝ)+1) * b * unit N k e) :
    ((18*n+12+t : ℕ) : ℝ) ≤ ((n : ℝ)+1) * (↑(b+18 : ℕ) : ℝ) * unit N k e := by
  have one := unit_one hn hk e
  have enough := mul_le_mul_of_nonneg_left one (show 0 ≤ (n:ℝ)+1 by positivity)
  push_cast
  linarith
theorem build_from_trace (P : OracleProgram) (start R d b e : ℕ) (I : Image)
    (hd : 5 ≤ d) (code : At P 0 (initial start))
    (make : Construct P start R d b e I) : Build P R d (b+18) e (Extended I) := by
  intro N a k edit C db hn hk hv w hw init
  have width : 5 * Nat.clog 2 (N+a+3) ≤ w := (Nat.mul_le_mul_right _ hd).trans hw
  obtain ⟨y,pre,hy⟩ := initial_run (P:=P) (exit:=start) code hn hk hv width edit
  obtain ⟨u,z,post,hpc,hin,time,table,hi⟩ := make N a k edit C db hn hk hv w hw y hy
  have both := pre.seq post
  refine ⟨18*db.length+12+u,?_⟩
  change Silent P C init _ ∧ _
  refine ⟨both.safe,?_⟩
  unfold init
  rw [both.ev]
  exact ⟨hpc,hin,post.out.trans hy.out,input_cost hn hk b e time,table,hi⟩
def linked (builder visit : OracleProgram) : OracleProgram :=
  let R := 28 + builder.length
  initial 28 ++ (builder ++ (.word (.read 13) :: (preamble (R+31) ++ (visit ++ cleanup R))))
theorem linked_at (builder visit : OracleProgram) :
    let R := 28 + builder.length
    let P := linked builder visit
    At P 0 (initial 28) ∧ At P 28 builder ∧ P[R]? = some (.word (.read 13)) ∧
    At P (R+1) (preamble (R+31)) ∧ At P (R+31) visit ∧
    At P (R+31+visit.length) (cleanup R) := by
  intro R P
  have all : StaticErrataOracleIndex.Build.At P 0
      (initial 28 ++ (builder ++ (.word (.read 13) :: (preamble (R+31) ++ (visit ++ cleanup R))))) := by
    intro i hi; rw [Nat.zero_add]; exact List.getElem?_eq_getElem hi
  exact ⟨all.left,all.right.left,all.right.right.hd,all.right.right.tail.left,
    all.right.right.tail.right.left,all.right.right.tail.right.right⟩
end Assembly
end DynApproxIdx.Main.StaticErrataOracleIndex
end
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open StaticErrataOracleIndex.Build (Staged stage stage_run Span raw)
open Leaf (Tape regs)
open Fast (labels tables)
variable {w : ℕ}
theorem root_tape {N a h k p m : ℕ} {C : Corpus} {db : Dictionary} {x ready : Config w}
    (hv : Valid N a C db) (hh : h < C.size)
    (hw : 5 * Nat.clog 2 (N+a+3) ≤ w) (hn : 2 ≤ N)
    (hdr : Meta ready m p) (clear : Dispatch.Stack x (p+5) (limit p N) (p+5)) (state : Root C h ready x m p) :
    Tape w C (regs x) p (raw C h) := by
  obtain ⟨_,_,lo,_,_⟩ := hdr
  obtain ⟨_,_,_,_,_,_,_,_,p0,p1,p2,p3,p4,_⟩ := state
  have room := clear.1.2.2.1
  unfold limit at room
  have bound := StaticErrataOracleIndex.Build.capacity hn hw
  have half := (StaticErrataOracleIndex.Build.quarters (StaticErrataOracleIndex.Build.fit hn hw).1).2
  have sz := hv.1
  unfold raw
  rw [Tape,Tape]
  exact ⟨by omega,p0,p1,p2,p3,⟨by simp [ErrataCosts.Seg.Valid],
    by simp only [Leaf.payload];omega⟩,by omega,by omega,p4⟩
def Populate (P : OracleProgram) (R d b e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ y : Config w, Staged N k edit C db 40 y →
    ∃ t : ℕ, ∃ z : Config w, Span P C y z t ∧ z.pc = R ∧ z.input = [] ∧
      (t : ℝ) ≤ ((db.length : ℝ)+1) * b * unit N k e ∧
      terminalTable z = labels edit k (entries C db) ∧ Extended (Stock I) N a k edit C db z
theorem stage_constructor {P : OracleProgram} {R d b e : ℕ} {I : Image}
    (hd : 5 ≤ d) (code : At P 28 (stage 28 40)) (make : Populate P R d b e I) :
    Construct P 28 R d (b+8) e (Stock I) := by
  intro N a k edit C db hn hk hv w hw y initial
  have width := (Nat.mul_le_mul_right (Nat.clog 2 (N+a+3)) hd).trans hw
  obtain ⟨mid,first,rows⟩ := stage_run (P:=P) (exit:=40) code hn hv width initial
  obtain ⟨t,z,last,hpc,hin,time,table,image⟩ := make N a k edit C db hn hk hv w hw mid rows
  refine ⟨_,z,first.seq last,hpc,hin,?_,table,image⟩
  have bound := mul_le_mul_of_nonneg_left (unit_one hn hk e)
    (show 0 ≤ (db.length:ℝ)+1 by positivity)
  push_cast
  linarith
structure Relations (w : ℕ) where
  resident : Dispatch.Request → Dispatch.Task w → ℕ → (ℕ → BitVec w) → Prop
  cursor : Dispatch.Request → Dispatch.Task w → ℕ → ℕ → (ℕ → BitVec w) → (ℕ → BitVec w) → Prop
def frame (P : OracleProgram) (ports : Dispatch.Ports) (N k p s e : ℕ) (edit : Bool)
    (C : Corpus) (db : Dictionary) (rels : Relations w) : Dispatch.Driver w :=
  ⟨P,C,ports,p+5,limit p N,s*(Nat.log 2 N + 1)^e,tables edit k (entries C db),edit,
   rels.resident,rels.cursor⟩
def Hooks (P : OracleProgram) (ports : Dispatch.Ports) (d s e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ ready : Config w, I N a k edit C db ready →
    ∀ h < C.size, ∀ m p, Meta ready m p →
    ∀ x : Config w, x.pc = ports.enter → Root C h ready x m p →
    Dispatch.Stack x (p+5) (limit p N) (p+5) → Dispatch.assigned (rootTask w p m) x 0 →
    Tape w C (regs x) p (raw C h) →
    ∃ rels : Relations w, rels.resident (k,wordAt C h,entries C db) (rootTask w p m) (p+5) x.mem ∧
      (Dispatch.Installed P ports → Dispatch.LocalCode (frame P ports N k p s e edit C db rels))
theorem driver_of_hooks {P : OracleProgram} {ports : Dispatch.Ports} {d s e : ℕ} {I : Image}
    (hd : 5 ≤ d) (control : Dispatch.Installed P ports) (localOps : Hooks P ports d s e I) :
    Driver P ports.enter ports.exit d s e I := by
  intro N a k edit C db hn hk hv w hw ready image h hh m p hdr x pc root stack task xs q
  have tape := root_tape (k:=k) hv hh ((Nat.mul_le_mul_right _ hd).trans hw) hn hdr
    stack root
  obtain ⟨rels,init,ops⟩ :=
    localOps N a k edit C db hn hk hv w hw ready image h hh m p hdr x pc root stack task tape
  have small : xs.length ≤ N := by
    simpa [xs,entries] using hv.2.2.2.1
  exact Dispatch.driver_kernel (ops control) (p:=q) (db:=xs) (t:=rootTask w p m)
    (x:=x) rfl small hk le_rfl ⟨pc,task,stack,init⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Native
open StaticErrataOracleIndex.Build (base Span Indexed publish publish_run Published Staged)
open Fast (labels)
variable {w : ℕ}
structure IndexedData (I : Image) (N a k : ℕ) (edit : Bool) (C : Corpus)
    (db : Dictionary) (x : Config w) (s m p : ℕ) : Prop where
  src : Reg x 53 s
  root : Reg x 58 m
  scratch : Reg x 59 p
  one : Reg x 44 1
  above : base w ≤ s
  fits : s + 1 + imageSize edit k C db < 2^w
  count : Reg x s (imageSize edit k C db)
  ids : Indexed (base w) x.mem (s+1) (labels edit k (entries C db))
  separate : 131 + imageSize edit k C db ≤ p
  room : limit p N < 2^(w-1)
  blank : ∀ j, p ≤ j → j < limit p N → x.mem j = 0
  stable : ∀ y : Config w, Meta y m p → (∀ j ≥ 131 + imageSize edit k C db, y.mem j = x.mem j) →
      I N a k edit C db y
theorem finish_ready {N a k s m p : ℕ} {edit : Bool} {C : Corpus} {db : Dictionary}
    {I : Image} {x y : Config w}
    (data : IndexedData I N a k edit C db x s m p)
    (post : Published x y (labels edit k (entries C db)) m p) :
    Extended (Stock I) N a k edit C db y := by
  let n := imageSize edit k C db
  have keep : ∀ i ≥ 131+n, y.mem i = x.mem i := fun i hi => post.keep i (by omega) (.inr hi)
  have num : (y.mem 128).toNat = n := (terminalTable_length y).symm.trans (congrArg List.length post.labels)
  have addr : 131+n ≤ p := data.separate
  have room := data.room
  have bound := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show w-1 ≤ w by omega)
  have clear : ∀ i, p ≤ i → i < limit p N → y.mem i = 0 :=
    fun i lo hi => (keep i (by omega)).trans (data.blank i lo hi)
  have hdr : Meta y m p := by
    unfold Meta; rw [num]
    refine ⟨post.rootPtr,post.stackPtr,by omega,?_,?_⟩
    · unfold limit at room;omega
    · intro i lo hi
      exact clear i lo (by unfold limit;omega)
  refine ⟨⟨data.stable y hdr keep,?_⟩,m,p,hdr⟩
  intro r t meta'
  have eq : t = p := meta'.2.1.symm.trans hdr.2.1
  subst t
  exact ⟨room,fun i lo hi => clear i (by omega) hi⟩
theorem publish_time {N k b e t n rows : ℕ} (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N)
    (hlen : (n : ℝ) ≤ PairedResources.F 105 (Real.logb 2 N) k * rows)
    (cost : (t : ℝ) ≤ ((rows : ℝ)+1) * b * unit N k e) :
    ((t+(9*n+17) : ℕ) : ℝ) ≤ ((rows : ℝ)+1) * (↑(b+26 : ℕ) : ℝ) * unit N k e := by
  have fac := growth_one hn hk
  have pos := unit_one hn hk e
  have le : PairedResources.F 105 (Real.logb 2 N) k ≤ unit N k e :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by simp))
  have hrows := hlen.trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg rows))
  push_cast
  nlinarith
def Indexing (P : OracleProgram) (finish d b e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ y : Config w, Staged N k edit C db 40 y →
    ∃ t : ℕ, ∃ x : Config w, Span P C y x t ∧ x.pc = finish ∧ x.input = [] ∧
      (t : ℝ) ≤ ((db.length : ℝ)+1) * b * unit N k e ∧
      ∃ s m p, IndexedData I N a k edit C db x s m p
theorem populate_index {P : OracleProgram} {finish d b e : ℕ} {I : Image}
    (hd : 20 ≤ d) (code : At P finish (publish finish))
    (build : Indexing P finish d b e I) :
    Populate P (finish+24) d (b+26) e I := by
  intro N a k edit C db hn hk hv w hw y loaded
  obtain ⟨t,x,part,pc,input,cost,s,m,p,data⟩ := build N a k edit C db hn hk hv w hw y loaded
  let ids := labels edit k (entries C db)
  have wide := (Nat.mul_le_mul_right (Nat.clog 2 (N+a+3)) hd).trans hw
  obtain ⟨low,half,_⟩ := low_room edit hn hk hv wide
  change limit (131+ids.length) N < base w at low
  unfold limit at low
  have hw' : 1 ≤ w := by
    by_contra! bad
    rw [show w = 0 by omega] at half; simp [base] at half
  have setup : At P x.pc (publish x.pc) := by rw [pc];exact code
  obtain ⟨z,tail,hz⟩ := publish_run C ids (P:=P) (x:=x) setup hw' (by omega) (by omega)
    (by omega : 131+ids.length ≤ base w) data.above data.fits
    data.one data.src data.root data.scratch data.count data.ids
  have len := (Fast.valid_layout edit k N a C db hn hk hv).1
  exact ⟨_,z,part.seq tail,hz.pc.trans (by rw [pc]),hz.inp.trans input,
    publish_time hn hk len cost,hz.labels,finish_ready data hz⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end
end

-- LeafEditBase
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j : ℕ} {C : Corpus} {m : Mem}
namespace Edit
inductive Node where
 | set (d : ℕ) (op : Op) (next : ℕ)
 | lt (i j yes no : ℕ)
 | store (ptr v next : ℕ)
def Node.code (a : ℕ → ℕ) : Node → OracleProgram
 | .set d op k => (Slot.set d op k).code a
 | .lt i j yes no => (Slot.lt i j yes no).code a
 | .store p v k => [.word (.store p v), .word (.jmp (a k)), .word .halt]
def Protect (i : ℕ) := 17 ≤ i ∧ i ≤ 31 ∧ i ≠ 22
abbrev Net := List Node
def tapeCode (g : Net) (b exit : ℕ) := g.flatMap (Node.code (addr b exit))
def TableLayout (P : OracleProgram) (g : Net) (a : ℕ → ℕ) :=
 ∀ i s, g[i]? = some s → placed P (a (i+1)) (s.code a)
theorem linked (g : Net) (P : OracleProgram) (b exit : ℕ) (h : placed P b (tapeCode g b exit)) :
    TableLayout P g (addr b exit) := by
  intro i s hi
  let a := addr b exit
  have aux (f : Net) (k : ℕ) (hk : f[k]? = some s) :
      ∀ j, j < (s.code a).length → (f.flatMap (Node.code a))[3*k+j]? = (s.code a)[j]? := by
    induction f generalizing k with
    | nil => simp at hk
    | cons t ts ih =>
      have ht : (t.code a).length = 3 := by cases t <;> rfl
      intro j hj
      cases k with
      | zero =>
        simp at hk
        subst t
        simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
        exact List.getElem?_append_left hj
      | succ k =>
        rw [List.flatMap_cons,List.getElem?_append_right (by rw [ht];omega),ht,show 3*(k+1)+j-3=3*k+j by omega]
        exact ih k (by simpa using hk) j hj
  intro j hj
  have hv := aux g i hi j hj
  rw [List.getElem?_eq_getElem hj] at hv
  obtain ⟨hu,he⟩ := List.getElem?_eq_some_iff.mp hv
  rw [addr, if_neg (by omega),Nat.add_sub_cancel, Nat.add_assoc]
  exact (h _ hu).trans (congrArg some he)
variable {x y : Config w} {P : OracleProgram}
theorem one_step (hs : step P C x = y) (hn : ¬ Completed P x)
    (hi : y.input = x.input) (ho : y.output = x.output)
    (hk : ∀ i, Protect i → y.mem i = x.mem i) : Sends P C Protect x y 1 [] := by
  refine ⟨1,le_rfl,hs,?_,?_,by simpa using ho⟩
  · intro j hj
    have : j = 0 := by omega
    subst j; exact hn
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact ⟨rfl,fun _ _ => rfl⟩
  rw [show run P C x 1 = y from hs]
  exact ⟨hi,hk⟩
theorem write_step {d : ℕ} {v : BitVec w} (hs : step P C x = x.assign d v)
    (hn : ¬ Completed P x) (hd : ¬ Protect d) : Sends P C Protect x (x.assign d v) 1 [] :=
  one_step hs hn rfl rfl (fun i hi => assign_mem_ne x d i _ (by rintro rfl; contradiction))
theorem op_step (op : Op) (d : ℕ) (pc : P[x.pc]? = some (op.ins d))
    (hm : Matches x m) (hs : op.safe m) (hw : op.eval C m < 2^w) (hd : ¬ Protect d) :
    ∃ y, Sends P C Protect x y 1 [] ∧ y.pc = x.pc+1 ∧ Matches y (Function.update m d (op.eval C m)) := by
  suffices ∃ v : BitVec w, step P C x = x.assign d v ∧ ¬ Completed P x ∧ v.toNat = op.eval C m by
    obtain ⟨v,h,hn,hv⟩ := this
    refine ⟨_,write_step h hn hd,rfl,?_⟩
    intro j hj
    by_cases h : j = d
    · subst j;rw [assign_mem_self,Function.update_self,hv]
    rw [assign_mem_ne _ _ _ _ h,Function.update_of_ne h,hm _ hj]
  cases op <;> simp only [Op.ins] at pc <;> simp only [Op.safe] at hs <;> simp only [Op.eval] at hw ⊢
  case one =>
    refine ⟨1,?_,s4b_not_completed_at _ _ _ pc (by simp),MachineLemmas.toNat_one hw⟩
    rw [step_word _ _ _ _ pc]
    simp [DynBrooks.step,List.getElem?_map,pc,underlying]
  case add i j =>
    refine ⟨_,s4b_step_add _ _ _ _ _ _ pc,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    rw [MachineLemmas.toNat_add_of_lt _ _ (by rwa [hm _ hs.1,hm _ hs.2]),hm _ hs.1,hm _ hs.2]
  case sub i j =>
    refine ⟨_,s4b_step_sub _ _ _ _ _ _ pc,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    rw [MachineLemmas.toNat_sub_of_le _ _ (by rw [hm _ hs.1,hm _ hs.2.1];exact hs.2.2),hm _ hs.1,hm _ hs.2.1]
  case div i j =>
    refine ⟨x.mem i / x.mem j,?_,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    · rw [step_word _ _ _ _ pc]
      simp [DynBrooks.step,List.getElem?_map,pc,underlying,BitVec.udiv_eq]
    rw [BitVec.toNat_udiv,hm _ hs.1,hm _ hs.2]
  case load i =>
    refine ⟨x.mem (x.mem i).toNat,?_,s4b_not_completed_at _ _ _ pc (by simp),?_⟩
    · rw [step_word _ _ _ _ pc]
      simp [DynBrooks.step,List.getElem?_map,pc,underlying]
    rw [hm _ hs.1,hm _ (by have := hs.2;omega)]
  case letter i j =>
    refine ⟨BitVec.ofNat w ((wordAt C (m i))[m j]?.getD 0),?_,?_,by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw]⟩
    · simp [step,pc,hm _ hs.1,hm _ hs.2]
    rintro ⟨_,r,h⟩;simp [pc] at h
  case lce i j k l =>
    refine ⟨BitVec.ofNat w (lcp ((wordAt C (m i)).drop (m j)) ((wordAt C (m k)).drop (m l))),?_,?_,
      by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw]⟩
    · simp [step,pc,hm _ hs.1,hm _ hs.2.1,hm _ hs.2.2.1,hm _ hs.2.2.2]
    rintro ⟨_,r,h⟩;simp [pc] at h
def Trip (g : Net) (w : ℕ) (C : Corpus) (i j n : ℕ) (m : Mem) (Q : Mem → Prop) :=
  ∀ (P : OracleProgram) (a : ℕ → ℕ), TableLayout P g a → ∀ {x : Config w}, x.pc = a i → Matches x m →
    ∃ y m', Sends P C Protect x y n [] ∧ y.pc = a j ∧ Matches y m' ∧ Q m'
variable {g : Net} {k n t d r s yes no : ℕ} {Q R : Mem → Prop}
theorem Trip.stop (h : Q m) : Trip g w C i i n m Q := by
  intro P a _ x hx hm
  refine ⟨x,m,⟨0,Nat.zero_le _,rfl,?_,?_,by simp⟩,hx,hm,h⟩
  · intro j hj;omega
  intro j hj
  have : j = 0 := by omega
  subst j;exact ⟨rfl,fun _ _ => rfl⟩
theorem Trip.bind (h : Trip g w C i j n m Q) (hn : n+t ≤ d)
    (f : ∀ m', Q m' → Trip g w C j k t m' R) : Trip g w C i k d m R := by
  intro P a ha x hx hm
  obtain ⟨y,u,hu,hy,hmu,hq⟩ := h P a ha hx hm
  obtain ⟨z,v,hv,hz,hmv,hr⟩ := f u hq P a ha hy hmu
  exact ⟨z,v,(hu.chain hv).weaken (fun _ h => h) hn,hz,hmv,hr⟩
theorem Trip.map (h : Trip g w C i j n m Q) (hn : n ≤ d) (f : ∀ m', Q m' → R m') :
    Trip g w C i j d m R :=
  h.bind (t := 0) (by omega) fun m' h' => Trip.stop (f m' h')
theorem jump (h : P[x.pc]? = some (.word (.jmp d))) :
    Sends P C Protect x {x with pc := d} 1 [] :=
  one_step (s4b_step_jmp _ _ _ _ h) (s4b_not_completed_at _ _ _ h (by simp)) rfl rfl (fun _ _ => rfl)
theorem Trip.write {op : Op} {v : ℕ} (h : g[i]? = some (.set d op k)) (hd : ¬ Protect d)
    (safe : op.safe m) (he : op.eval C m = v) (fit : v < 2^w) (hn : 2 ≤ n)
    (next : Trip g w C k j (n-2) (Function.update m d v) Q) : Trip g w C (i+1) j n m Q := by
  intro P a ha x hx hm
  have h0 : P[x.pc]? = some (op.ins d) := by rw [hx];exact ha i _ h 0 (by simp [Node.code, Slot.code])
  obtain ⟨y,hy,py,my⟩ := op_step op d h0 hm safe (he.symm ▸ fit : op.eval C m < 2^w) hd
  rw [he] at my
  have h1 : P[y.pc]? = some (.word (.jmp (a k))) := by rw [py,hx];exact ha i _ h 1 (by simp [Node.code, Slot.code])
  obtain ⟨z,m',hz,pz,mz,hq⟩ := next P a ha (x := {y with pc := a k}) rfl my
  exact ⟨z,m',((hy.chain (jump h1)).chain hz).weaken (fun _ h => h) (by omega),pz,mz,hq⟩
theorem Trip.branch (h : g[i]? = some (.lt r s yes no)) (hr : r ≠ 127) (hs : s ≠ 127)
    (hw : 1 ≤ w) (hrw : m r < 2^(w-1)) (hsw : m s < 2^(w-1))
    (hk : (if m r < m s then yes else no) = k) (hn : 3 ≤ n)
    (next : Trip g w C k j (n-3) m Q) : Trip g w C (i+1) j n m Q := by
  intro P a ha x hx hm
  have h0 : P[x.pc]? = some (.word (.sub 127 r s)) := by rw [hx];exact ha i _ h 0 (by simp [Node.code, Slot.code])
  let y := x.assign 127 (x.mem r - x.mem s)
  have hy : Sends P C Protect x y 1 [] := write_step (s4b_step_sub _ _ _ _ _ _ h0)
    (s4b_not_completed_at _ _ _ h0 (by simp)) (by simp [Protect])
  have my : Matches y m := by
    intro u hu;rw [show y.mem u = x.mem u from assign_mem_ne _ _ _ _ hu,hm _ hu]
  have py : y.pc = a (i+1)+1 := by change x.pc+1 = _;rw [hx]
  have h1 : P[y.pc]? = some (.word (.bltz 127 (a yes))) := by rw [py]; exact ha i _ h 1 (by simp [Node.code, Slot.code])
  have h127 : y.mem 127 = x.mem r - x.mem s := assign_mem_self _ _ _
  have hn1 := s4b_not_completed_at _ _ _ h1 (by simp)
  have hv : Sends P C Protect y {y with pc := a k} 2 [] := by
    by_cases hl : m r < m s
    · rw [if_pos hl] at hk
      subst k
      have hh := s4b_step_bltz_taken P C y _ _ h1 (by rw [h127];exact s4b_msb_sub_lt _ _ hw (by rwa [hm _ hr,hm _ hs]) (by rwa [hm _ hs]))
      exact (one_step hh hn1 rfl rfl (fun _ _ => rfl)).weaken (fun _ h => h) (by decide)
    rw [if_neg hl] at hk
    subst k
    have hh := s4b_step_bltz_fall P C y _ _ h1 (by rw [h127];exact s4b_msb_sub_ge _ _ (by rw [hm _ hr,hm _ hs];omega) (by rwa [hm _ hr]))
    have h2 : P[y.pc+1]? = some (.word (.jmp (a no))) := by rw [py];exact ha i _ h 2 (by simp [Node.code, Slot.code])
    exact (one_step hh hn1 rfl rfl (fun _ _ => rfl)).chain (jump (x := {y with pc := y.pc+1}) h2)
  obtain ⟨z,m',hz,pz,mz,hq⟩ := next P a ha (x := {y with pc := a k}) rfl my
  exact ⟨z,m',((hy.chain hv).chain hz).weaken (fun _ h => h) (by omega),pz,mz,hq⟩
theorem Trip.store {v : ℕ} (h : g[i]? = some (.store d v k)) (hd : d ≠ 127) (hv : v ≠ 127)
    (hp : 128 ≤ m d) (hn : 2 ≤ n)
    (next : Trip g w C k j (n-2) (Function.update m (m d) (m v)) Q) :
    Trip g w C (i+1) j n m Q := by
  intro P a ha x hx hm
  have h0 : P[x.pc]? = some (.word (.store d v)) := by rw [hx];exact ha i _ h 0 (by simp [Node.code, Slot.code])
  let y := x.assign (m d) (x.mem v)
  have hy : Sends P C Protect x y 1 [] := by
    apply write_step _ (s4b_not_completed_at _ _ _ h0 (by simp)) (by unfold Protect;omega)
    rw [step_word _ _ _ _ h0]
    simp [DynBrooks.step,List.getElem?_map,h0,underlying,hm _ hd]
  have my : Matches y (Function.update m (m d) (m v)) := by
    intro l hl
    by_cases hs : l = m d
    · subst l;rw [show y.mem (m d) = x.mem v from assign_mem_self _ _ _,Function.update_self,hm _ hv]
    rw [show y.mem l = x.mem l from assign_mem_ne _ _ _ _ hs,Function.update_of_ne hs,hm _ hl]
  have py : y.pc = x.pc+1 := rfl
  have h1 : P[y.pc]? = some (.word (.jmp (a k))) := by rw [py,hx];exact ha i _ h 1 (by simp [Node.code, Slot.code])
  obtain ⟨z,m',hz,pz,mz,hq⟩ := next P a ha (x := {y with pc := a k}) rfl my
  exact ⟨z,m',((hy.chain (jump h1)).chain hz).weaken (fun _ h => h) (by omega),pz,mz,hq⟩
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafEditCode
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
def edits : Net := [
  .set 60 (.sub 17 17) 2,
  .set 61 .one 3,
  .set 62 (.add 61 61) 4,
  .set 63 (.add 62 61) 5,
  .set 64 (.add 63 61) 6,
  .set 65 (.add 64 61) 7,
  .set 35 (.add 31 60) 8,
  .set 36 (.add 34 60) 9,
  .set 32 (.add 17 60) 10,
  .lt 22 63 32 11,
  .lt 36 61 32 12,
  .set 37 (.load 32) 13,
  .lt 37 61 32 14,
  .set 32 (.add 32 61) 15,
  .set 38 (.load 32) 16,
  .set 32 (.add 32 61) 17,
  .set 39 (.load 32) 18,
  .set 32 (.add 32 61) 19,
  .set 40 (.load 32) 20,
  .set 32 (.add 32 61) 21,
  .lt 36 40 22 23,
  .set 40 (.add 36 60) 23,
  .set 36 (.sub 36 40) 24,
  .store 35 37 25,
  .set 35 (.add 35 61) 26,
  .store 35 38 27,
  .set 35 (.add 35 61) 28,
  .store 35 39 29,
  .set 35 (.add 35 61) 30,
  .store 35 40 31,
  .set 35 (.add 35 61) 11,
  .lt 22 64 63 33,
  .set 36 (.add 34 60) 34,
  .set 32 (.add 33 60) 35,
  .set 37 (.load 32) 36,
  .lt 37 61 50 37,
  .set 32 (.add 32 61) 38,
  .set 38 (.load 32) 39,
  .set 32 (.add 32 61) 40,
  .set 39 (.load 32) 41,
  .set 32 (.add 32 61) 42,
  .set 40 (.load 32) 43,
  .set 32 (.add 32 61) 44,
  .lt 36 40 46 45,
  .set 36 (.sub 36 40) 35,
  .lt 37 62 47 51,
  .set 39 (.add 39 36) 48,
  .set 38 (.letter 38 39) 51,
  .set 60 (.add 60 60) 51,
  .set 38 (.add 60 60) 51,
  .set 37 (.add 62 60) 52,
  .set 39 (.add 60 60) 53,
  .set 40 .one 54,
  .store 35 37 55,
  .set 35 (.add 35 61) 56,
  .store 35 38 57,
  .set 35 (.add 35 61) 58,
  .store 35 39 59,
  .set 35 (.add 35 61) 60,
  .store 35 40 61,
  .set 35 (.add 35 61) 63,
  .set 60 (.add 60 60) 63,
  .set 32 (.add 17 60) 64,
  .lt 22 61 68 65,
  .lt 22 62 69 66,
  .lt 22 64 70 67,
  .lt 22 65 69 70,
  .set 36 (.add 60 60) 71,
  .set 36 (.add 34 60) 71,
  .set 36 (.add 34 61) 71,
  .set 37 (.load 32) 72,
  .lt 37 61 94 73,
  .set 32 (.add 32 61) 74,
  .set 38 (.load 32) 75,
  .set 32 (.add 32 61) 76,
  .set 39 (.load 32) 77,
  .set 32 (.add 32 61) 78,
  .set 40 (.load 32) 79,
  .set 32 (.add 32 61) 80,
  .lt 36 61 86 81,
  .lt 36 40 83 82,
  .set 36 (.sub 36 40) 71,
  .set 39 (.add 39 36) 84,
  .set 40 (.sub 40 36) 85,
  .set 36 (.add 60 60) 86,
  .store 35 37 87,
  .set 35 (.add 35 61) 88,
  .store 35 38 89,
  .set 35 (.add 35 61) 90,
  .store 35 39 91,
  .set 35 (.add 35 61) 92,
  .store 35 40 93,
  .set 35 (.add 35 61) 71,
  .store 35 60 95,
  .set 22 (.add 31 60) 0,
  .set 60 (.sub 17 17) 97,
  .set 61 .one 98,
  .set 35 (.add 31 60) 99,
  .set 37 (.load 35) 100,
  .lt 37 61 108 101,
  .store 35 60 102,
  .set 35 (.add 35 61) 103,
  .store 35 60 104,
  .set 35 (.add 35 61) 105,
  .store 35 60 106,
  .set 35 (.add 35 61) 107,
  .store 35 60 108,
  .set 35 (.add 35 61) 109,
  .lt 37 61 0 99 ]
def editCode (b exit : ℕ) := tapeCode edits b exit
def clearCode (b exit : ℕ) : OracleProgram :=
  .word (.jmp (addr (b+1) exit 96)) :: tapeCode edits (b+1) exit
def Fixed (m : Mem) := m 60=0 ∧ m 61=1 ∧ m 62=2 ∧ m 63=3 ∧ m 64=4 ∧ m 65=5
def Saved (m z : Mem) (p n : ℕ) :=
  ∀ i, i ≤ 31 ∨ i = 33 ∨ i = 34 ∨ (60 ≤ i ∧ (i < p ∨ p + 4*n ≤ i)) → z i = m i
def Record (m : Mem) (p : ℕ) (s : Seg) :=
  m p = tag s ∧ m (p+1) = payload s ∧ m (p+2) = off s ∧ m (p+3) = s.n
def Blocks (w : ℕ) (C : Corpus) (m : Mem) (p : ℕ) : Desc → Prop
  | [] => True
  | s::D => Record m p s ∧ Good w C s ∧ Blocks w C m (p+4) D
def Out (w : ℕ) (C : Corpus) (m z : Mem) (D : Desc) :=
  Saved m z (m 35) D.length ∧ z 35 = m 35 + 4*D.length ∧ Blocks w C z (m 35) D
def Room (w : ℕ) (m : Mem) (D : Desc) :=
  128 ≤ m 35 ∧ m 35 + 4*D.length < 2^(w-1)
def Below (m : Mem) (p : ℕ) (D : Desc) := p + 4*D.length < m 35
theorem Blocks.frame (hb : Blocks w C m p D) (f : ∀ i, p ≤ i → i < p+4*D.length → z i = m i) :
    Blocks w C z p D := by
  induction D generalizing p with
  | nil => trivial
  | cons s D ih =>
    obtain ⟨⟨hk,hv,ho,hn⟩,hg,ht⟩ := hb
    simp only [List.length_cons] at f
    refine ⟨⟨?_,?_,?_,?_⟩,hg,ih ht (fun i hl hu => f i (by omega) (by omega))⟩
    all_goals rw [f _ (by omega) (by omega)];assumption
theorem Blocks.append (hb : Blocks w C m p D) (ht : Blocks w C m (p+4*D.length) E) :
    Blocks w C m p (D++E) := by
  induction D generalizing p with
  | nil => simpa using ht
  | cons s D ih =>
    simp only [List.length_cons] at ht
    exact ⟨hb.1,hb.2.1,ih hb.2.2 (by rw [show p+4+4*D.length=p+4*(D.length+1) by omega];exact ht)⟩
theorem Blocks.tape (hb : Blocks w C m p D) (hp : 128 ≤ p) (hh : p+4*D.length < 2^(w-1))
    (hz : m (p+4*D.length) = 0) : Tape w C m p D := by
  induction D generalizing p with
  | nil => simp only [List.length_nil,mul_zero,add_zero] at *;exact ⟨hp,hh,hz⟩
  | cons s D ih =>
    obtain ⟨⟨hk,hv,ho,hn⟩,hg,ht⟩ := hb
    simp only [List.length_cons] at hh hz
    exact ⟨hp,hk,hv,ho,hn,hg,ih ht (by omega) (by omega)
      (by rw [show p+4+4*D.length=p+4*(D.length+1) by omega];exact hz)⟩
theorem Saved.tape (hf : Saved m z a n) (h : Tape w C m p D) (hl : p + 4*D.length < a) :
    Tape w C z p D := by
  induction D generalizing p with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero] at hl
    have hp := h.1
    exact ⟨hp,h.2.1,(hf _ (by omega)).trans h.2.2⟩
  | cons s D ih =>
    obtain ⟨hp,hk,hv,ho,hn,hg,ht⟩ := h
    simp only [List.length_cons] at hl
    exact ⟨hp,(hf _ (by omega)).trans hk,(hf _ (by omega)).trans hv,
      (hf _ (by omega)).trans ho,(hf _ (by omega)).trans hn,hg,ih ht (by omega)⟩
theorem Saved.fixed (hf : Saved m z p n) (hp : 128 ≤ p) (hc : Fixed m) : Fixed z := by
  unfold Fixed
  rw [hf 60 (by omega),hf 61 (by omega),hf 62 (by omega),hf 63 (by omega),hf 64 (by omega),hf 65 (by omega)]
  exact hc
theorem Out.empty (h : Saved m z (m 35) 0) (he : z 35 = m 35) : Out w C m z [] :=
  ⟨h,by simpa using he,by trivial⟩
theorem Out.join (h : Out w C m z D) (g : Out w C z y E) (hp : 128 ≤ m 35) :
    Out w C m y (D++E) := by
  obtain ⟨f,he,hb⟩ := h
  obtain ⟨k,hf,ht⟩ := g
  rw [he] at k ht
  unfold Out
  rw [List.length_append]
  exact ⟨fun i hi => (k i (by omega)).trans (f i (by omega)),by omega,
    (hb.frame (fun i hl hu => k i (by omega))).append ht⟩
theorem Out.fixed (h : Out w C m z D) (hp : 128 ≤ m 35) (hc : Fixed m) : Fixed z :=
  h.1.fixed hp hc
theorem Out.read (h : Out w C m z D) (ht : Tape w C m p E) (hl : Below m p E) :
    Tape w C z p E := h.1.tape ht hl
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafEditOps
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
theorem Trip.put {g : Net} {Q : Mem → Prop} (h : g[i]? = some (.store d v k)) (hd : d ≠ 127) (hv : v ≠ 127)
    (hp : m d = p) (hq : m v = q) (hl : 128 ≤ p) (hn : 2 ≤ n)
    (next : Trip g w C k j (n-2) (Function.update m p q) Q) :
    Trip g w C (i+1) j n m Q := by
  subst p q
  exact Trip.store h hd hv hl hn next
def Fetched (m z : Mem) (s : Seg) :=
  (∀ i, i ≠ 32 → (i < 37 ∨ 40 < i) → z i = m i) ∧ z 32 = m 32+4 ∧ Head z 37 s
def Wrote (w : ℕ) (C : Corpus) (m z : Mem) (s : Seg) :=
  Out w C m z [s] ∧ z 32 = m 32 ∧ z 36 = m 36
theorem nil12 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) []) :
    Trip edits w C 12 32 5 m (fun z => Frame m z 37 37) := by
  have h1 := hc.2.1
  have h := ht.bounds
  have h0 := ht.2.2
  have hb := hw.size
  apply Trip.write (i := 11) (d := 37) (op := (.load 32)) (k := 13) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 12) (r := 37) (s := 61) (yes := 32) (no := 14) (k := 32)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · simp [Function.update_apply,h1,h0] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop
  intro u hu
  simp [Function.update_apply,show u ≠ 37 by omega]
theorem fetch12 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) (s::D)) :
    Trip edits w C 12 21 19 m (fun z => Fetched m z s) := by
  have h1 := hc.2.1
  have hb := hw.size
  obtain ⟨hp,hk,hv,ho,hn,hg,ht'⟩ := ht
  have hb' := ht'.bounds
  have h := hg.bounds hw
  apply Trip.write (i := 11) (d := 37) (op := (.load 32)) (k := 13) (v := tag s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 12) (r := 37) (s := 61) (yes := 32) (no := 14) (k := 14)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 13) (d := 32) (op := (.add 32 61)) (k := 15) (v := m 32+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 14) (d := 38) (op := (.load 32)) (k := 16) (v := payload s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 15) (d := 32) (op := (.add 32 61)) (k := 17) (v := m 32+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 16) (d := 39) (op := (.load 32)) (k := 18) (v := off s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 17) (d := 32) (op := (.add 32 61)) (k := 19) (v := m 32+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 18) (d := 40) (op := (.load 32)) (k := 20) (v := s.n)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 19) (d := 32) (op := (.add 32 61)) (k := 21) (v := m 32+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hne hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 37 by omega,show i ≠ 38 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega]
  · simp [Head,Function.update_apply]
theorem nil35 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) []) :
    Trip edits w C 35 50 5 m (fun z => Frame m z 37 37) := by
  have h1 := hc.2.1
  have h := ht.bounds
  have h0 := ht.2.2
  have hb := hw.size
  apply Trip.write (i := 34) (d := 37) (op := (.load 32)) (k := 36) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 35) (r := 37) (s := 61) (yes := 50) (no := 37) (k := 50)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · simp [Function.update_apply,h1,h0] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop
  intro u hu
  simp [Function.update_apply,show u ≠ 37 by omega]
theorem fetch35 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) (s::D)) :
    Trip edits w C 35 44 19 m (fun z => Fetched m z s) := by
  have h1 := hc.2.1
  have hb := hw.size
  obtain ⟨hp,hk,hv,ho,hn,hg,ht'⟩ := ht
  have hb' := ht'.bounds
  have h := hg.bounds hw
  apply Trip.write (i := 34) (d := 37) (op := (.load 32)) (k := 36) (v := tag s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 35) (r := 37) (s := 61) (yes := 50) (no := 37) (k := 37)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 36) (d := 32) (op := (.add 32 61)) (k := 38) (v := m 32+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 37) (d := 38) (op := (.load 32)) (k := 39) (v := payload s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 38) (d := 32) (op := (.add 32 61)) (k := 40) (v := m 32+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 39) (d := 39) (op := (.load 32)) (k := 41) (v := off s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 40) (d := 32) (op := (.add 32 61)) (k := 42) (v := m 32+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 41) (d := 40) (op := (.load 32)) (k := 43) (v := s.n)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 42) (d := 32) (op := (.add 32 61)) (k := 44) (v := m 32+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hne hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 37 by omega,show i ≠ 38 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega]
  · simp [Head,Function.update_apply]
theorem nil71 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) []) :
    Trip edits w C 71 94 5 m (fun z => Frame m z 37 37) := by
  have h1 := hc.2.1
  have h := ht.bounds
  have h0 := ht.2.2
  have hb := hw.size
  apply Trip.write (i := 70) (d := 37) (op := (.load 32)) (k := 72) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 71) (r := 37) (s := 61) (yes := 94) (no := 73) (k := 94)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · simp [Function.update_apply,h1,h0] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop
  intro u hu
  simp [Function.update_apply,show u ≠ 37 by omega]
theorem fetch71 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) (s::D)) :
    Trip edits w C 71 80 19 m (fun z => Fetched m z s) := by
  have h1 := hc.2.1
  have hb := hw.size
  obtain ⟨hp,hk,hv,ho,hn,hg,ht'⟩ := ht
  have hb' := ht'.bounds
  have h := hg.bounds hw
  apply Trip.write (i := 70) (d := 37) (op := (.load 32)) (k := 72) (v := tag s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 71) (r := 37) (s := 61) (yes := 94) (no := 73) (k := 73)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 72) (d := 32) (op := (.add 32 61)) (k := 74) (v := m 32+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 73) (d := 38) (op := (.load 32)) (k := 75) (v := payload s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 74) (d := 32) (op := (.add 32 61)) (k := 76) (v := m 32+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 75) (d := 39) (op := (.load 32)) (k := 77) (v := off s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 76) (d := 32) (op := (.add 32 61)) (k := 78) (v := m 32+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 77) (d := 40) (op := (.load 32)) (k := 79) (v := s.n)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 78) (d := 32) (op := (.add 32 61)) (k := 80) (v := m 32+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hne hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 37 by omega,show i ≠ 38 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega]
  · simp [Head,Function.update_apply]
theorem emit24 (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hp : 128 ≤ m 35) (hl : m 35 + 4 < 2^(w-1)) :
    Trip edits w C 24 11 16 m (fun z => Wrote w C m z s) := by
  have h1 := hc.2.1
  have hb := hw.size
  apply Trip.put (i := 23) (d := 35) (v := 37) (k := 25) (p := m 35+0) (q := m 37)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 24) (d := 35) (op := (.add 35 61)) (k := 26) (v := m 35+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 25) (d := 35) (v := 38) (k := 27) (p := m 35+1) (q := m 38)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 26) (d := 35) (op := (.add 35 61)) (k := 28) (v := m 35+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 27) (d := 35) (v := 39) (k := 29) (p := m 35+2) (q := m 39)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 28) (d := 35) (op := (.add 35 61)) (k := 30) (v := m 35+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 29) (d := 35) (v := 40) (k := 31) (p := m 35+3) (q := m 40)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 30) (d := 35) (op := (.add 35 61)) (k := 11) (v := m 35+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro u hu
    simp only [List.length_cons,List.length_nil] at hu
    simp [Function.update_apply,show u ≠ 35 by omega,show u ≠ m 35 by omega,
      show u ≠ m 35 + 1 by omega,show u ≠ m 35 + 2 by omega,show u ≠ m 35 + 3 by omega]
  · simp [Function.update_apply]
  · refine ⟨?_,hg,by trivial⟩
    obtain ⟨hk,hv,ho,hn⟩ := hh
    norm_num at hv ho hn
    simp [Record,Function.update_apply,hk,hv,ho,hn] <;> split_ifs <;> omega
  all_goals simp [Function.update_apply] <;> split_ifs <;> omega
theorem emit54 (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hp : 128 ≤ m 35) (hl : m 35 + 4 < 2^(w-1)) :
    Trip edits w C 54 63 16 m (fun z => Wrote w C m z s) := by
  have h1 := hc.2.1
  have hb := hw.size
  apply Trip.put (i := 53) (d := 35) (v := 37) (k := 55) (p := m 35+0) (q := m 37)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 54) (d := 35) (op := (.add 35 61)) (k := 56) (v := m 35+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 55) (d := 35) (v := 38) (k := 57) (p := m 35+1) (q := m 38)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 56) (d := 35) (op := (.add 35 61)) (k := 58) (v := m 35+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 57) (d := 35) (v := 39) (k := 59) (p := m 35+2) (q := m 39)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 58) (d := 35) (op := (.add 35 61)) (k := 60) (v := m 35+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 59) (d := 35) (v := 40) (k := 61) (p := m 35+3) (q := m 40)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 60) (d := 35) (op := (.add 35 61)) (k := 63) (v := m 35+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro u hu
    simp only [List.length_cons,List.length_nil] at hu
    simp [Function.update_apply,show u ≠ 35 by omega,show u ≠ m 35 by omega,
      show u ≠ m 35 + 1 by omega,show u ≠ m 35 + 2 by omega,show u ≠ m 35 + 3 by omega]
  · simp [Function.update_apply]
  · refine ⟨?_,hg,by trivial⟩
    obtain ⟨hk,hv,ho,hn⟩ := hh
    norm_num at hv ho hn
    simp [Record,Function.update_apply,hk,hv,ho,hn] <;> split_ifs <;> omega
  all_goals simp [Function.update_apply] <;> split_ifs <;> omega
theorem emit86 (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hp : 128 ≤ m 35) (hl : m 35 + 4 < 2^(w-1)) :
    Trip edits w C 86 71 16 m (fun z => Wrote w C m z s) := by
  have h1 := hc.2.1
  have hb := hw.size
  apply Trip.put (i := 85) (d := 35) (v := 37) (k := 87) (p := m 35+0) (q := m 37)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 86) (d := 35) (op := (.add 35 61)) (k := 88) (v := m 35+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 87) (d := 35) (v := 38) (k := 89) (p := m 35+1) (q := m 38)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 88) (d := 35) (op := (.add 35 61)) (k := 90) (v := m 35+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 89) (d := 35) (v := 39) (k := 91) (p := m 35+2) (q := m 39)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 90) (d := 35) (op := (.add 35 61)) (k := 92) (v := m 35+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 91) (d := 35) (v := 40) (k := 93) (p := m 35+3) (q := m 40)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 92) (d := 35) (op := (.add 35 61)) (k := 71) (v := m 35+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro u hu
    simp only [List.length_cons,List.length_nil] at hu
    simp [Function.update_apply,show u ≠ 35 by omega,show u ≠ m 35 by omega,
      show u ≠ m 35 + 1 by omega,show u ≠ m 35 + 2 by omega,show u ≠ m 35 + 3 by omega]
  · simp [Function.update_apply]
  · refine ⟨?_,hg,by trivial⟩
    obtain ⟨hk,hv,ho,hn⟩ := hh
    norm_num at hv ho hn
    simp [Record,Function.update_apply,hk,hv,ho,hn] <;> split_ifs <;> omega
  all_goals simp [Function.update_apply] <;> split_ifs <;> omega
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafEditMoves
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
def Same (m z : Mem) := ∀ i, i ≤ 31 ∨ i=33 ∨ i=34 ∨ i=35 ∨ 60 ≤ i → z i = m i
theorem Same.const (h : Same m z) (hc : Fixed m) : Fixed z := by
  unfold Fixed
  rw [h 60 (by omega),h 61 (by omega),h 62 (by omega),h 63 (by omega),h 64 (by omega),h 65 (by omega)]
  exact hc
theorem Same.trans (h : Same m z) (g : Same z y) : Same m y :=
  fun i hi => (g i hi).trans (h i hi)
theorem Same.out (h : Same m z) (g : Out w C z y D) : Out w C m y D := by
  obtain ⟨f,hp,hb⟩ := g
  rw [h 35 (by omega)] at *
  exact ⟨fun i hi => (f i hi).trans (h i (by omega)),hp,hb⟩
theorem Same.empty (h : Same m z) : Out w C m z [] :=
  Out.empty (fun i hi => h i (by omega)) (h 35 (by omega))
theorem Fetched.same (h : Fetched m z s) : Same m z :=
  fun i hi => h.1 i (by omega) (by omega)
theorem same_step {i j : ℕ} (h : Frame m z i j) (hl : 36 ≤ i) (hu : j < 60) : Same m z :=
  fun k hk => h k (by omega)
def cap (s : Seg) (d : ℕ) := if d < s.n then s.cut d else s
theorem cap_good (hg : Good w C s) (hd : 0 < d) : Good w C (cap s d) := by
  unfold cap;split
  · rename_i h
    refine ⟨Seg.Valid.cut _ _ hg.1 _ h.le,?_⟩
    cases s with
    | span _ _ _ => exact hg.2
    | lit x => simp [Seg.n] at h;omega
  exact hg
def Changed (m z : Mem) (s : Seg) (d : ℕ) :=
  Same m z ∧ z 32 = m 32 ∧ z 36 = d ∧ Head z 37 s
theorem taken (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hd : 0 < m 36) (hl : m 36 < 2^(w-1)) :
    Trip edits w C 21 24 7 m (fun z => Changed m z (cap s (m 36)) (m 36 - s.n)) := by
  have h := hg.bounds hw
  have hb := hw.size
  have h0 := hc.1
  have hn : m 40 = s.n := hh.2.2.2
  by_cases lt : m 36 < s.n
  · apply Trip.branch (i := 20) (r := 36) (s := 40) (yes := 22) (no := 23) (k := 22)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hn,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hn,h0]) <;> omega
    · simp [Function.update_apply,hn,h0] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 21) (d := 40) (op := (.add 36 60)) (k := 23) (v := m 36)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,hn,h0] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,hn,h0] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.write (i := 22) (d := 36) (op := (.sub 36 40)) (k := 24) (v := 0)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,hn,h0] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,hn,h0] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi; simp [Function.update_apply,show i ≠ 40 by omega,show i ≠ 36 by omega]
    · simp [Function.update_apply]
    · simp [Function.update_apply] <;> omega
    obtain ⟨hk,hv,ho,_⟩ := hh
    norm_num at hv ho
    rw [cap,if_pos lt]
    cases s with
    | span _ _ _ => simp [Head,Function.update_apply,hk,hv,ho,tag,payload,off,Seg.cut,Seg.n]
    | lit x => simp [Seg.n] at lt;omega
  · apply Trip.branch (i := 20) (r := 36) (s := 40) (yes := 22) (no := 23) (k := 23)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hn,h0]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hn,h0]) <;> omega
    · simp [Function.update_apply,hn,h0] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 22) (d := 36) (op := (.sub 36 40)) (k := 24) (v := m 36-s.n)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,hn,h0] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,hn,h0] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi; simp [Function.update_apply,show i ≠ 40 by omega,show i ≠ 36 by omega]
    · simp [Function.update_apply]
    · simp [Function.update_apply] <;> omega
    rw [cap,if_neg lt]
    simpa [Head,Function.update_apply] using hh
theorem skipped (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hd : m 36 = 0 ∨ m 36 < s.n) (hl : m 36 < 2^(w-1)) :
    Trip edits w C 80 86 12 m (fun z => Changed m z (s.rest (m 36)) 0) := by
  have h := hg.bounds hw
  have hb := hw.size
  have h0 := hc.1
  have h1 := hc.2.1
  have hn : m 40 = s.n := hh.2.2.2
  have ho : m 39 = off s := hh.2.2.1
  by_cases hz : m 36 = 0
  · apply Trip.branch (i := 79) (r := 36) (s := 61) (yes := 86) (no := 81) (k := 86)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h1,hz]) <;> omega
    · simp [Function.update_apply,h1,hz] <;> first | omega | split <;> omega
    · decide
    apply Trip.stop
    refine ⟨fun _ _ => rfl,rfl,hz,?_⟩
    rw [hz]
    cases s <;> exact hh
  · have lt := hd.resolve_left hz
    apply Trip.branch (i := 79) (r := 36) (s := 61) (yes := 86) (no := 81) (k := 81)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1]) <;> omega
    · simp [Function.update_apply,h0,h1] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 80) (r := 36) (s := 40) (yes := 83) (no := 82) (k := 83)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1]) <;> omega
    · simp [Function.update_apply,h0,h1] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 82) (d := 39) (op := (.add 39 36)) (k := 84) (v := m 39 + m 36)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.write (i := 83) (d := 40) (op := (.sub 40 36)) (k := 85) (v := m 40 - m 36)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.write (i := 84) (d := 36) (op := (.add 60 60)) (k := 86) (v := 0)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi; simp [Function.update_apply,show i ≠ 39 by omega,show i ≠ 40 by omega,show i ≠ 36 by omega]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    apply hh.rest lt <;> simp [Function.update_apply]
theorem bypass80 (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hd : s.n ≤ m 36) (hd0 : m 36 ≠ 0) (hl : m 36 < 2^(w-1)) :
    Trip edits w C 80 71 8 m (fun z => Frame m z 36 36 ∧ z 36 = m 36 - s.n) := by
  have h := hg.bounds hw
  have hb := hw.size
  have h1 := hc.2.1
  have hn : m 40 = s.n := hh.2.2.2
  apply Trip.branch (i := 79) (r := 36) (s := 61) (yes := 86) (no := 81) (k := 81)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · simp [Function.update_apply,hn,h1] <;> first | omega | split <;> omega
  · decide
  apply Trip.branch (i := 80) (r := 36) (s := 40) (yes := 83) (no := 82) (k := 82)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · simp [Function.update_apply,hn,h1] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 81) (d := 36) (op := (.sub 36 40)) (k := 71) (v := m 36-s.n)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hn,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hn,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,by simp [Function.update_apply]⟩
  intro i hi;simp [Function.update_apply,show i ≠ 36 by omega]
theorem bypass44 (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hd : s.n ≤ m 36)  (hl : m 36 < 2^(w-1)) :
    Trip edits w C 44 35 8 m (fun z => Frame m z 36 36 ∧ z 36 = m 36 - s.n) := by
  have h := hg.bounds hw
  have hb := hw.size
  have h1 := hc.2.1
  have hn : m 40 = s.n := hh.2.2.2
  apply Trip.branch (i := 43) (r := 36) (s := 40) (yes := 46) (no := 45) (k := 45)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · simp [Function.update_apply,hn,h1] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 44) (d := 36) (op := (.sub 36 40)) (k := 35) (v := m 36-s.n)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hn,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hn,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,by simp [Function.update_apply]⟩
  intro i hi;simp [Function.update_apply,show i ≠ 36 by omega]
theorem take_more (hw : Small w C) (hc : Fixed m) (hl : m 36 < 2^(w-1)) (hd : m 36 ≠ 0) :
    Trip edits w C 11 12 3 m (fun z => z = m) := by
  have h1 := hc.2.1
  have hb := hw.size
  apply Trip.branch (i := 10) (r := 36) (s := 61) (yes := 32) (no := 12) (k := 12)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop;rfl
theorem take_zero (hw : Small w C) (hc : Fixed m) (hl : m 36 < 2^(w-1)) (hd : m 36 = 0) :
    Trip edits w C 11 32 3 m (fun z => z = m) := by
  have h1 := hc.2.1
  have hb := hw.size
  apply Trip.branch (i := 10) (r := 36) (s := 61) (yes := 32) (no := 12) (k := 32)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1]) <;> omega
  · simp [Function.update_apply,h1] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop;rfl
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafSlices
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
def Readable (w : ℕ) (C : Corpus) (m : Mem) (D : Desc) (d : ℕ) :=
  Fixed m ∧ Tape w C m (m 32) D ∧ Below m (m 32) D ∧ m 36 = d ∧ d < 2^(w-1)
theorem Readable.next (h : Readable w C m (s::D) d) (g : Fetched m z s) :
    Readable w C z D d := by
  obtain ⟨hc,⟨_,_,_,_,_,_,ht⟩,hl,hd,hw⟩ := h
  unfold Below at hl
  simp only [List.length_cons] at hl
  rw [← g.2.1] at ht
  have h35 := g.same 35 (by omega)
  have hp := g.2.1
  exact ⟨g.same.const hc,ht.frame (fun i hi => g.same i (by omega)),
    by unfold Below;omega,(g.1 _ (by decide) (by decide)).trans hd,hw⟩
theorem Readable.change (h : Readable w C m D d) (hf : Same m z) (hp : z 32 = m 32)
    (hz : z 36 = n) (hn : n ≤ d) : Readable w C z D n := by
  obtain ⟨hc,ht,hl,hd,hw⟩ := h
  rw [← hp] at ht
  exact ⟨hf.const hc,ht.frame (fun i hi => hf i (by omega)),
    by unfold Below;rw [hp,hf 35 (by omega)];exact hl,hz,by omega⟩
theorem Readable.wrote (h : Readable w C m D d) (hp : 128 ≤ m 35) (hw : Wrote w C m z s) :
    Readable w C z D d := by
  obtain ⟨hc,ht,hl,hd,hw'⟩ := h
  obtain ⟨g,h32,h36⟩ := hw
  have h35 := g.2.1
  have ht' := g.read ht hl
  rw [← h32] at ht'
  exact ⟨g.fixed hp hc,ht',by unfold Below at *;omega,h36.trans hd,hw'⟩
theorem take_eq (hs : Good w C s) (hd : d ≠ 0) :
    Desc.take (wordAt C) d (s::D) = cap s d :: Desc.take (wordAt C) (d - s.n) D := by
  rw [Desc.take,if_neg hd,Seg.len_eq_n _ _ hs.1,cap]
  split
  · rename_i h
    rw [Nat.sub_eq_zero_of_le h.le]
    cases D <;> simp [Desc.take]
  rfl
theorem drop_eq (hs : Good w C s) (hd : d = 0 ∨ d < s.n) :
    Desc.drop (wordAt C) d (s::D) = s.rest d :: Desc.drop (wordAt C) 0 D := by
  have h : Desc.drop (wordAt C) 0 D = D := by cases D <;> simp [Desc.drop]
  rw [h,Desc.drop,Seg.len_eq_n _ _ hs.1]
  by_cases hz : d = 0
  · subst d;cases s <;> rfl
  rw [if_neg hz,if_pos (hd.resolve_left hz)]
theorem drop_skip (hs : Good w C s) (hd : d ≠ 0) (he : s.n ≤ d) :
    Desc.drop (wordAt C) d (s::D) = Desc.drop (wordAt C) (d - s.n) D := by
  rw [Desc.drop,if_neg hd,Seg.len_eq_n _ _ hs.1,if_neg (not_lt.mpr he)]
theorem take_run (hw : Small w C) (D : Desc) (h : Readable w C m D d)
    (hs : Room w m (Desc.take (wordAt C) d D)) :
    Trip edits w C 11 32 (48*D.length+8) m (fun z => Out w C m z (Desc.take (wordAt C) d D)) := by
  induction D generalizing m d with
  | nil =>
    rw [Desc.take]
    by_cases hz : m 36 = 0
    · apply (take_zero hw h.1 (by rw [h.2.2.2.1];exact h.2.2.2.2) hz).map (by simp)
      intro z he;subst z;exact Same.empty (fun _ _ => rfl)
    apply (take_more hw h.1 (by rw [h.2.2.2.1];exact h.2.2.2.2) hz).bind (t := 5) le_rfl
    intro z he;subst z
    apply (nil12 hw h.1 h.2.1).map le_rfl
    exact fun _ f => (same_step f (by decide) (by decide)).empty
  | cons s D ih =>
    have hm := h.2.2.2.1
    have hl := h.2.2.2.2
    by_cases hz : d = 0
    · rw [Desc.take,if_pos hz]
      apply (take_zero hw h.1 (by omega) (by omega)).map (by omega)
      intro z he;subst z;exact Same.empty (fun _ _ => rfl)
    have hg : Good w C s := h.2.1.2.2.2.2.2.1
    rw [take_eq hg hz] at hs ⊢
    obtain ⟨hp,hb⟩ := hs
    simp only [List.length_cons] at hb ⊢
    apply (take_more hw h.1 (by omega) (by omega)).bind (t := 48*D.length+53) (by omega)
    intro z he;subst z
    apply (fetch12 hw h.1 h.2.1).bind (t := 48*D.length+34) (by omega)
    intro z f
    have h' := h.next f
    have h36 := h'.2.2.2.1
    apply (taken hw h'.1 f.2.2 hg (by omega) (by omega)).bind (t := 48*D.length+27) (by omega)
    intro y hy
    rw [h36] at hy
    obtain ⟨g,h32,h36',hh⟩ := hy
    have h'' := h'.change g h32 h36' (Nat.sub_le ..)
    have fg := f.same.trans g
    have h35 := fg 35 (by omega)
    apply (emit24 hw h''.1 hh (cap_good hg (by omega)) (by omega) (by omega)).bind
      (t := 48*D.length+8) (by omega)
    intro u hu
    have h35' := hu.1.2.1
    simp only [List.length_cons,List.length_nil] at h35'
    apply (ih (h''.wrote (by omega) hu) ⟨by omega,by omega⟩).map le_rfl
    intro x hx
    exact fg.out (hu.1.join hx (by omega))
theorem drop_run (hw : Small w C) (D : Desc) (h : Readable w C m D d)
    (hs : Room w m (Desc.drop (wordAt C) d D)) :
    Trip edits w C 71 94 (48*D.length+5) m (fun z => Out w C m z (Desc.drop (wordAt C) d D)) := by
  induction D generalizing m d with
  | nil =>
    rw [Desc.drop]
    apply (nil71 hw h.1 h.2.1).map le_rfl
    exact fun _ f => (same_step f (by decide) (by decide)).empty
  | cons s D ih =>
    have hg : Good w C s := h.2.1.2.2.2.2.2.1
    simp only [List.length_cons]
    apply (fetch71 hw h.1 h.2.1).bind (t := 48*D.length+34) (by omega)
    intro z f
    have h' := h.next f
    have h36 := h'.2.2.2.1
    have hl := h'.2.2.2.2
    by_cases hdrop : d = 0 ∨ d < s.n
    · rw [drop_eq hg hdrop] at hs ⊢
      obtain ⟨hp,hb⟩ := hs
      simp only [List.length_cons] at hb
      apply (skipped hw h'.1 f.2.2 hg (by rwa [h36]) (by omega)).bind (t := 48*D.length+22) (by omega)
      intro y hy
      rw [h36] at hy
      obtain ⟨g,h32,h36',hh⟩ := hy
      have h'' := h'.change g h32 h36' (Nat.zero_le _)
      have fg := f.same.trans g
      have h35 := fg 35 (by omega)
      have hv : Good w C (s.rest d) := by
        rcases hdrop with rfl|lt
        · cases s <;> exact hg
        exact hg.rest lt
      apply (emit86 hw h''.1 hh hv (by omega) (by omega)).bind (t := 48*D.length+5) (by omega)
      intro u hu
      have h35' := hu.1.2.1
      simp only [List.length_cons,List.length_nil] at h35'
      apply (ih (h''.wrote (by omega) hu) ⟨by omega,by omega⟩).map le_rfl
      intro x hx
      exact fg.out (hu.1.join hx (by omega))
    rw [drop_skip hg (by omega : d ≠ 0) (by omega)] at hs ⊢
    apply (bypass80 hw h'.1 f.2.2 hg (by omega) (by omega) (by omega)).bind
      (t := 48*D.length+5) (by omega)
    rintro y ⟨g,hy⟩
    rw [h36] at hy
    have hg' := same_step g (by decide) (by decide)
    have fg := f.same.trans hg'
    have h'' := h'.change hg' (g 32 (by decide)) hy (Nat.sub_le ..)
    apply (ih h'' (by unfold Room;rw [fg 35 (by omega)];exact hs)).map le_rfl
    exact fun _ hx => fg.out hx
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafLookup
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
def valueAt (C : Corpus) (D : Desc) (d : ℕ) := ((spell C D)[d]?).getD 0
theorem zeroLetter (hw : Small w C) (hc : Fixed m) :
    Trip edits w C 50 51 2 m (fun z => Same m z ∧ z 38 = 0) := by
  have h0 := hc.1
  have hb := hw.size
  apply Trip.write (i := 49) (d := 38) (op := (.add 60 60)) (k := 51) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,by simp [Function.update_apply]⟩
  intro i hi;simp [Function.update_apply,show i ≠ 38 by omega]
theorem extract (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s) (hd : m 36 < s.n) :
    Trip edits w C 44 51 10 m (fun z => Same m z ∧ z 38 = sym C s (m 36)) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h := hg.bounds hw
  obtain ⟨hk,hv,ho,hn⟩ := hh
  norm_num at hv ho hn
  cases s with
  | span i o n =>
    simp only [tag,Seg.n,payload,off] at hk hv ho hn hd h
    have hl : o + m 36 < (wordAt C i).length := by
      have h' : o+n ≤ (wordAt C i).length := hg.1
      omega
    have ha := (hw.2 i).2 _ (List.getElem_mem hl)
    apply Trip.branch (i := 43) (r := 36) (s := 40) (yes := 46) (no := 45) (k := 46)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 45) (r := 37) (s := 62) (yes := 47) (no := 51) (k := 47)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 46) (d := 39) (op := (.add 39 36)) (k := 48) (v := o + m 36)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.write (i := 47) (d := 38) (op := (.letter 38 39)) (k := 51) (v := ((wordAt C i)[o + m 36]?).getD 0)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · rw [List.getElem?_eq_getElem hl];simp;omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro j hj;simp [Function.update_apply,show j ≠ 38 by omega,show j ≠ 39 by omega]
    simp [sym,val,Seg.word,Function.update_apply,List.getElem?_take,hd]
  | lit x =>
    simp only [tag,Seg.n,payload,off] at hk hv ho hn hd h
    have hz : m 36 = 0 := by omega
    apply Trip.branch (i := 43) (r := 36) (s := 40) (yes := 46) (no := 45) (k := 46)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hz] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 45) (r := 37) (s := 62) (yes := 47) (no := 51) (k := 51)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hz] <;> first | omega | split <;> omega
    · decide
    apply Trip.stop
    exact ⟨fun _ _ => rfl,by simp [sym,val,Seg.word,hv,hz]⟩
theorem lookup (hw : Small w C) (D : Desc) (h : Readable w C m D d) :
    Trip edits w C 35 51 (28*D.length+8+2*D.length) m
      (fun z => Same m z ∧ z 38 = valueAt C D d ∧ z 38 < 2^(w-1)) := by
  induction D generalizing m d with
  | nil =>
    apply (nil35 hw h.1 h.2.1).bind (t := 2) (by simp)
    intro y hy
    have f := same_step hy (by decide) (by decide)
    apply (zeroLetter hw (f.const h.1)).map le_rfl
    rintro z ⟨g,hz⟩
    exact ⟨f.trans g,by simp [valueAt,spell,hz,Desc.word_nil],by have := hw.size;omega⟩
  | cons s D ih =>
    have hg : Good w C s := h.2.1.2.2.2.2.2.1
    simp only [List.length_cons]
    apply (fetch35 hw h.1 h.2.1).bind (t := 30*D.length+19) (by omega)
    intro y f
    have h' := h.next f
    have h36 := h'.2.2.2.1
    have hl := h'.2.2.2.2
    have he : (val C s).length = s.n := Seg.word_length _ _ hg.1
    change Trip edits w C 44 51 _ y (fun z =>
      Same m z ∧ z 38 = ((val C s ++ spell C D)[d]?).getD 0 ∧ z 38 < 2^(w-1))
    by_cases hd : d < s.n
    · apply (extract hw h'.1 f.2.2 hg (by omega)).map (by omega)
      rintro z ⟨g,hz⟩
      rw [h36] at hz
      exact ⟨f.same.trans g,by rw [List.getElem?_append_left (by omega)];exact hz,
        by rw [hz];exact sym_lt hw hg hd⟩
    apply (bypass44 hw h'.1 f.2.2 hg (by omega) (by omega)).bind (t := 28*D.length+8+2*D.length) (by omega)
    rintro z ⟨k,hz⟩
    rw [h36] at hz
    have h'' := h'.change (same_step k (by decide) (by decide)) (k 32 (by decide)) hz (Nat.sub_le ..)
    apply (ih h'').map le_rfl
    rintro u ⟨g,hu,hh⟩
    rw [List.getElem?_append_right (by omega),he]
    exact ⟨(f.same.trans (same_step k (by decide) (by decide))).trans g,hu,hh⟩
theorem prepLiteral (hw : Small w C) (hc : Fixed m) :
    Trip edits w C 51 54 6 m (fun z => Same m z ∧ Head z 37 (.lit (m 38))) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h0 := hc.1
  apply Trip.write (i := 50) (d := 37) (op := (.add 62 60)) (k := 52) (v := 2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 51) (d := 39) (op := (.add 60 60)) (k := 53) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 52) (d := 40) (op := .one) (k := 54) (v := 1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h2,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hi;simp [Function.update_apply,show i ≠ 37 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega]
  simp [Head,Function.update_apply,tag,payload,off,Seg.n]
theorem insert_run (hw : Small w C) (D : Desc) (h : Readable w C m D d)
    (hp : 128 ≤ m 35) (hl : m 35+4 < 2^(w-1)) :
    Trip edits w C 35 63 (30*D.length+30) m (fun z => Out w C m z [.lit (valueAt C D d)]) := by
  apply (lookup hw D h).bind (t := 22) (by omega)
  rintro z ⟨f,hz,hb⟩
  apply (prepLiteral hw (f.const h.1)).bind (t := 16) le_rfl
  rintro u ⟨g,hh⟩
  have fg := f.trans g
  have h35 := fg 35 (by omega)
  apply (emit54 hw (fg.const h.1) hh ⟨trivial,hb⟩ (by omega) (by omega)).map le_rfl
  intro v hv
  rw [← hz]
  exact fg.out hv.1
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafProbe
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
def probeNet : Net := [
  .set 60 (.sub 17 17) 2,
  .set 61 .one 3,
  .set 62 (.add 61 61) 4,
  .set 63 (.add 62 61) 5,
  .set 64 (.add 63 61) 6,
  .set 65 (.add 64 61) 7,
  .set 36 (.add 34 60) 8,
  .set 32 (.add 17 60) 35] ++
  List.replicate 26 (.set 60 (.sub 17 17) 0) ++ [
  .set 37 (.load 32) 36,
  .lt 37 61 50 37,
  .set 32 (.add 32 61) 38,
  .set 38 (.load 32) 39,
  .set 32 (.add 32 61) 40,
  .set 39 (.load 32) 41,
  .set 32 (.add 32 61) 42,
  .set 40 (.load 32) 43,
  .set 32 (.add 32 61) 44,
  .lt 36 40 46 45,
  .set 36 (.sub 36 40) 35,
  .lt 37 62 47 51,
  .set 39 (.add 39 36) 48,
  .set 38 (.letter 38 39) 51,
  .set 60 (.add 60 60) 51,
  .set 38 (.add 60 60) 51,
  .set 60 (.sub 17 17) 0 ]
def probeCode (b exit : ℕ) := tapeCode probeNet b exit
def Reader (w : ℕ) (C : Corpus) (m : Mem) (D : Desc) (d : ℕ) :=
  Fixed m ∧ Tape w C m (m 32) D ∧ True ∧ m 36 = d ∧ d < 2^(w-1)
theorem Reader.next (h : Reader w C m (s::D) d) (g : Fetched m z s) :
    Reader w C z D d := by
  obtain ⟨hc,⟨_,_,_,_,_,_,ht⟩,_,hd,hw⟩ := h
  rw [← g.2.1] at ht
  exact ⟨g.same.const hc,ht.frame (fun i hi => g.same i (by omega)),
    trivial,(g.1 _ (by decide) (by decide)).trans hd,hw⟩
theorem Reader.change (h : Reader w C m D d) (hf : Same m z) (hp : z 32 = m 32)
    (hz : z 36 = n) (hn : n ≤ d) : Reader w C z D n := by
  obtain ⟨hc,ht,_,hd,hw⟩ := h
  rw [← hp] at ht
  exact ⟨hf.const hc,ht.frame (fun i hi => hf i (by omega)),trivial,hz,by omega⟩
theorem probe_nil35 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) []) :
    Trip probeNet w C 35 50 5 m (fun z => Frame m z 37 37) := by
  have h1 := hc.2.1
  have h := ht.bounds
  have h0 := ht.2.2
  have hb := hw.size
  apply Trip.write (i := 34) (d := 37) (op := (.load 32)) (k := 36) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 35) (r := 37) (s := 61) (yes := 50) (no := 37) (k := 50)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h0]) <;> omega
  · simp [Function.update_apply,h1,h0] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop
  intro u hu
  simp [Function.update_apply,show u ≠ 37 by omega]
theorem probe_fetch35 (hw : Small w C) (hc : Fixed m) (ht : Tape w C m (m 32) (s::D)) :
    Trip probeNet w C 35 44 19 m (fun z => Fetched m z s) := by
  have h1 := hc.2.1
  have hb := hw.size
  obtain ⟨hp,hk,hv,ho,hn,hg,ht'⟩ := ht
  have hb' := ht'.bounds
  have h := hg.bounds hw
  apply Trip.write (i := 34) (d := 37) (op := (.load 32)) (k := 36) (v := tag s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 35) (r := 37) (s := 61) (yes := 50) (no := 37) (k := 37)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,hk,hv,ho,hn]) <;> omega
  · simp [Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 36) (d := 32) (op := (.add 32 61)) (k := 38) (v := m 32+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 37) (d := 38) (op := (.load 32)) (k := 39) (v := payload s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 38) (d := 32) (op := (.add 32 61)) (k := 40) (v := m 32+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 39) (d := 39) (op := (.load 32)) (k := 41) (v := off s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 40) (d := 32) (op := (.add 32 61)) (k := 42) (v := m 32+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 41) (d := 40) (op := (.load 32)) (k := 43) (v := s.n)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 42) (d := 32) (op := (.add 32 61)) (k := 44) (v := m 32+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h1,hk,hv,ho,hn] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hne hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 37 by omega,show i ≠ 38 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega]
  · simp [Head,Function.update_apply]
theorem probe_bypass44 (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s)
    (hd : s.n ≤ m 36)  (hl : m 36 < 2^(w-1)) :
    Trip probeNet w C 44 35 8 m (fun z => Frame m z 36 36 ∧ z 36 = m 36 - s.n) := by
  have h := hg.bounds hw
  have hb := hw.size
  have h1 := hc.2.1
  have hn : m 40 = s.n := hh.2.2.2
  apply Trip.branch (i := 43) (r := 36) (s := 40) (yes := 46) (no := 45) (k := 45)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hn,h1]) <;> omega
  · simp [Function.update_apply,hn,h1] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 44) (d := 36) (op := (.sub 36 40)) (k := 35) (v := m 36-s.n)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hn,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hn,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,by simp [Function.update_apply]⟩
  intro i hi;simp [Function.update_apply,show i ≠ 36 by omega]
theorem probe_zeroLetter (hw : Small w C) (hc : Fixed m) :
    Trip probeNet w C 50 51 2 m (fun z => Same m z ∧ z 38 = 0) := by
  have h0 := hc.1
  have hb := hw.size
  apply Trip.write (i := 49) (d := 38) (op := (.add 60 60)) (k := 51) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,by simp [Function.update_apply]⟩
  intro i hi;simp [Function.update_apply,show i ≠ 38 by omega]
theorem probe_extract (hw : Small w C) (hc : Fixed m) (hh : Head m 37 s) (hg : Good w C s) (hd : m 36 < s.n) :
    Trip probeNet w C 44 51 10 m (fun z => Same m z ∧ z 38 = sym C s (m 36)) := by
  have hb := hw.size
  have h2 := hc.2.2.1
  have h := hg.bounds hw
  obtain ⟨hk,hv,ho,hn⟩ := hh
  norm_num at hv ho hn
  cases s with
  | span i o n =>
    simp only [tag,Seg.n,payload,off] at hk hv ho hn hd h
    have hl : o + m 36 < (wordAt C i).length := by
      have h' : o+n ≤ (wordAt C i).length := hg.1
      omega
    have ha := (hw.2 i).2 _ (List.getElem_mem hl)
    apply Trip.branch (i := 43) (r := 36) (s := 40) (yes := 46) (no := 45) (k := 46)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 45) (r := 37) (s := 62) (yes := 47) (no := 51) (k := 47)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hv,ho]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 46) (d := 39) (op := (.add 39 36)) (k := 48) (v := o + m 36)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.write (i := 47) (d := 38) (op := (.letter 38 39)) (k := 51) (v := ((wordAt C i)[o + m 36]?).getD 0)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,hk,h2,hn,hv,ho] <;> first | omega | split_ifs <;> omega
    · rw [List.getElem?_eq_getElem hl];simp;omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro j hj;simp [Function.update_apply,show j ≠ 38 by omega,show j ≠ 39 by omega]
    simp [sym,val,Seg.word,Function.update_apply,List.getElem?_take,hd]
  | lit x =>
    simp only [tag,Seg.n,payload,off] at hk hv ho hn hd h
    have hz : m 36 = 0 := by omega
    apply Trip.branch (i := 43) (r := 36) (s := 40) (yes := 46) (no := 45) (k := 46)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hz] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 45) (r := 37) (s := 62) (yes := 47) (no := 51) (k := 51)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,hk,h2,hn,hz]) <;> omega
    · simp [Function.update_apply,hk,h2,hn,hz] <;> first | omega | split <;> omega
    · decide
    apply Trip.stop
    exact ⟨fun _ _ => rfl,by simp [sym,val,Seg.word,hv,hz]⟩
theorem probe_lookup (hw : Small w C) (D : Desc) (h : Reader w C m D d) :
    Trip probeNet w C 35 51 (28*D.length+8+2*D.length) m
      (fun z => Same m z ∧ z 38 = valueAt C D d ∧ z 38 < 2^(w-1)) := by
  induction D generalizing m d with
  | nil =>
    apply (probe_nil35 hw h.1 h.2.1).bind (t := 2) (by simp)
    intro y hy
    have f := same_step hy (by decide) (by decide)
    apply (probe_zeroLetter hw (f.const h.1)).map le_rfl
    rintro z ⟨g,hz⟩
    exact ⟨f.trans g,by simp [valueAt,spell,hz,Desc.word_nil],by have := hw.size;omega⟩
  | cons s D ih =>
    have hg : Good w C s := h.2.1.2.2.2.2.2.1
    simp only [List.length_cons]
    apply (probe_fetch35 hw h.1 h.2.1).bind (t := 30*D.length+19) (by omega)
    intro y f
    have h' := h.next f
    have h36 := h'.2.2.2.1
    have hl := h'.2.2.2.2
    have he : (val C s).length = s.n := Seg.word_length _ _ hg.1
    change Trip probeNet w C 44 51 _ y (fun z =>
      Same m z ∧ z 38 = ((val C s ++ spell C D)[d]?).getD 0 ∧ z 38 < 2^(w-1))
    by_cases hd : d < s.n
    · apply (probe_extract hw h'.1 f.2.2 hg (by omega)).map (by omega)
      rintro z ⟨g,hz⟩
      rw [h36] at hz
      exact ⟨f.same.trans g,by rw [List.getElem?_append_left (by omega)];exact hz,
        by rw [hz];exact sym_lt hw hg hd⟩
    apply (probe_bypass44 hw h'.1 f.2.2 hg (by omega) (by omega)).bind (t := 28*D.length+8+2*D.length) (by omega)
    rintro z ⟨k,hz⟩
    rw [h36] at hz
    have h'' := h'.change (same_step k (by decide) (by decide)) (k 32 (by decide)) hz (Nat.sub_le ..)
    apply (ih h'').map le_rfl
    rintro u ⟨g,hu,hh⟩
    rw [List.getElem?_append_right (by omega),he]
    exact ⟨(f.same.trans (same_step k (by decide) (by decide))).trans g,hu,hh⟩
theorem probe_init (hw : Small w C) (hp : m 17 < 2^(w-1)) (hd : m 34 < 2^(w-1)) :
    Trip probeNet w C 1 35 16 m (fun z =>
      (∀ i, i ≤ 31 ∨ i = 34 ∨ 128 ≤ i → z i = m i) ∧
      Fixed z ∧ z 32 = m 17 ∧ z 36 = m 34) := by
  have hb := hw.size
  have hl : 5 < 2^w := lt_of_lt_of_le (by decide : 5 < 2^4) (Nat.pow_le_pow_right (by decide) hw.1)
  apply Trip.write (i := 0) (d := 60) (op := (.sub 17 17)) (k := 2) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 1) (d := 61) (op := .one) (k := 3) (v := 1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 2) (d := 62) (op := (.add 61 61)) (k := 4) (v := 2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 3) (d := 63) (op := (.add 62 61)) (k := 5) (v := 3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 4) (d := 64) (op := (.add 63 61)) (k := 6) (v := 4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 5) (d := 65) (op := (.add 64 61)) (k := 7) (v := 5)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 6) (d := 36) (op := (.add 34 60)) (k := 8) (v := m 34)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 7) (d := 32) (op := (.add 17 60)) (k := 35) (v := m 17)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega,show i ≠ 60 by omega,show i ≠ 61 by omega,show i ≠ 62 by omega,show i ≠ 63 by omega,show i ≠ 64 by omega,show i ≠ 65 by omega]
  · simp [Fixed,Function.update_apply]
theorem probe_path (hw : Small w C) (hp : Tape w C m (m 17) D) (hd : m 34 < 2^(w-1)) :
    Trip probeNet w C 1 0 (30*D.length+26) m (fun z =>
      (∀ i, i ≤ 31 ∨ i = 34 ∨ 128 ≤ i → z i = m i) ∧
      z 38 = valueAt C D (m 34) ∧ z 38 < 2^(w-1)) := by
  apply (probe_init hw hp.bounds.2 hd).bind (t := 30*D.length+10) (by omega)
  rintro z ⟨f,hc,h32,h36⟩
  have hr : Reader w C z D (m 34) :=
    ⟨hc,by rw [h32];exact hp.frame (fun i hi => f i (by omega)),trivial,h36,hd⟩
  apply (probe_lookup hw D hr).bind (t := 2) (by omega)
  rintro y ⟨g,hy,hb⟩
  apply Trip.write (i := 50) (d := 60) (op := (.sub 17 17)) (k := 0) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · positivity
  · decide
  apply Trip.stop
  refine ⟨?_,by simp [Function.update_apply,hy];omega⟩
  intro i hi
  rw [Function.update_of_ne (by omega),g _ (by omega),f _ hi]
theorem probe_run {P : OracleProgram} {b exit : ℕ} {x : Config w}
    (hw : Small w C) (hP : placed P b (probeCode b exit)) (hx : x.pc = b)
    (hp : Tape w C (regs x) (regs x 17) D) (hd : regs x 34 < 2^(w-1)) :
    ∃ y, Sends P C Protect x y (30*D.length+26) [] ∧ y.pc = exit ∧
      (∀ i, i ≤ 31 ∨ i = 34 ∨ 128 ≤ i → y.mem i = x.mem i) ∧
      regs y 38 = ((spell C D).drop (regs x 34)).headD 0 ∧ regs y 38 < 2^(w-1) := by
  obtain ⟨y,z,hy,py,hz,f,h38,hl⟩ := probe_path hw hp hd P _ (linked _ _ _ _ hP)
    (x := x) (by simpa [addr] using hx) (fun _ _ => rfl)
  refine ⟨y,hy,py,?_,?_,by rw [regs,hz 38 (by decide)];exact hl⟩
  · intro i hi
    exact BitVec.eq_of_toNat_eq ((hz i (by omega)).trans (f i hi))
  · rw [regs,hz 38 (by decide),h38]
    simp [valueAt,List.headD_eq_head?_getD,List.head?_drop]
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafSearchOps
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
variable {T : Rows} {a b c h d : ℕ}
theorem begin_search (hw : Small w C) (ht : Vector w C m (m 18) T) :
    Path search w C 80 65 12 m (fun z => Stays m z ∧ Reg z 0 T.length 0) := by
  obtain ⟨hp,hl,hm,_⟩ := ht
  have hb := hw.size
  apply Path.write (i := 79) (d := 5) (op := (.sub 17 17)) (k := 81) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm] <;> omega
  · simp [Op.eval,Function.update_apply,hm] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 80) (d := 6) (op := .one) (k := 82) (v := 1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm] <;> omega
  · simp [Op.eval,Function.update_apply,hm] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 81) (d := 7) (op := (.add 6 6)) (k := 83) (v := 2)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm] <;> omega
  · simp [Op.eval,Function.update_apply,hm] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 82) (d := 3) (op := (.add 5 5)) (k := 77) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm] <;> omega
  · simp [Op.eval,Function.update_apply,hm] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 76) (d := 1) (op := (.add 5 5)) (k := 78) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm] <;> omega
  · simp [Op.eval,Function.update_apply,hm] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 77) (d := 2) (op := (.load 18)) (k := 65) (v := T.length)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm] <;> omega
  · simp [Op.eval,Function.update_apply,hm] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [Function.update_apply]
  · intro i hi; unfold Keep at hi
    simp [Function.update_apply,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega]
  · simp [Reg,Function.update_apply]
theorem second_search (hw : Small w C) (ht : Vector w C m (m 18) T)
    (ha : m 1 < 2^w) (h3 : m 3 = 0) (h5 : m 5 = 0) (h6 : m 6 = 1) (h7 : m 7 = 2) :
    Path search w C 74 65 11 m (fun z => (∀ i, Keep i → z i = m i) ∧ z 9 = m 1 ∧ Reg z 0 T.length 1) := by
  obtain ⟨hp,hl,hm,_⟩ := ht
  have hb := hw.size
  apply Path.branch (i := 73) (r := 3) (s := 6) (yes := 75) (no := 79) (k := 75)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hm,h3,h5,h6,h7]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hm,h3,h5,h6,h7]) <;> omega
  · simp [Function.update_apply,hm,h3,h5,h6,h7] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 74) (d := 9) (op := (.add 1 5)) (k := 76) (v := m 1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm,h3,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,hm,h3,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 75) (d := 3) (op := .one) (k := 77) (v := 1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm,h3,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,hm,h3,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 76) (d := 1) (op := (.add 5 5)) (k := 78) (v := 0)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm,h3,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,hm,h3,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 77) (d := 2) (op := (.load 18)) (k := 65) (v := T.length)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,hm,h3,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,hm,h3,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨?_,?_⟩
  · intro i hi; unfold Keep at hi
    simp [Function.update_apply,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 9 by omega]
  · simp [Reg,Function.update_apply,h5,h6,h7]
theorem finish_search (hw : Small w C) (h : m 9 ≤ m 1) (ha : m 1 < 2^w) (h3 : m 3 = 1) (h6 : m 6 = 1) :
    Path search w C 74 0 5 m (fun z => z 9 = m 9 ∧ z 10 = m 1 - m 9) := by
  have hb := hw.size
  apply Path.branch (i := 73) (r := 3) (s := 6) (yes := 75) (no := 79) (k := 79)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h6]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h6]) <;> omega
  · simp [Function.update_apply,h3,h6] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 78) (d := 10) (op := (.sub 1 9)) (k := 0) (v := m 1 - m 9)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h3,h6] <;> omega
  · simp [Op.eval,Function.update_apply,h3,h6] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  simp [Function.update_apply]
theorem loop_done (hw : Small w C) (ha : m 1 = m 2) (hb : m 2 < 2^(w-1)) :
    Path search w C 65 74 3 m (fun z => z = m) := by
  apply Path.branch (i := 64) (r := 1) (s := 2) (yes := 66) (no := 74) (k := 74)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,ha]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,ha]) <;> omega
  · simp [Function.update_apply,ha] <;> first | omega | split <;> omega
  · decide
  apply Path.stop;rfl
theorem midpoint (hw : Small w C) (hin : Input w C m D T) (hr : Reg m a b c)
    (hab : a < b) (hb : b ≤ T.length) :
    Path search w C 65 1 17 m (Pivot m a b c (a+(b-a)/2)) := by
  have hmid : a+(b-a)/2 < T.length := by omega
  have hm := hin.ptr hmid
  obtain ⟨hp,hl,hv,ht⟩ := hin.2
  have hb' := hw.size
  obtain ⟨h1,h2,h3,h5,h6,h7⟩ := hr
  apply Path.branch (i := 64) (r := 1) (s := 2) (yes := 66) (no := 74) (k := 66)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h2,h5,h6,h7]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h1,h2,h5,h6,h7]) <;> omega
  · simp [Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 65) (d := 4) (op := (.sub 2 1)) (k := 67) (v := b-a)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h2,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 66) (d := 4) (op := (.div 4 7)) (k := 68) (v := (b-a)/2)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h2,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 67) (d := 4) (op := (.add 1 4)) (k := 69) (v := a+(b-a)/2)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h2,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 68) (d := 8) (op := (.add 18 4)) (k := 70) (v := m 18 + (a+(b-a)/2))
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h2,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 69) (d := 8) (op := (.add 8 6)) (k := 71) (v := m 18 + (a+(b-a)/2) + 1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h2,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 70) (d := 33) (op := (.load 8)) (k := 72) (v := m (m 18 + (a+(b-a)/2) + 1))
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h2,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.write (i := 71) (d := 32) (op := (.add 17 5)) (k := 1) (v := m 17)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h1,h2,h5,h6,h7] <;> omega
  · simp [Op.eval,Function.update_apply,h1,h2,h5,h6,h7] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [Function.update_apply]
  · intro i hi; unfold Keep at hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 33 by omega,show i ≠ 4 by omega,show i ≠ 8 by omega]
  · simp [Reg,Function.update_apply,h1,h2,h3,h5,h6,h7]
theorem branch_lo (hw : Small w C) (hr : Reg m a b c)
    (hc : c ≤ 1) (h4 : m 4 = i) (hi : i < b) (hb : b < 2^(w-1))
    (h35 : m 35 ≤ 2) (he : m 35 ≤ c) :
    Path search w C 62 65 5 m (fun z => Stays m z ∧ Reg z (i+1) b c) := by
  have hb' := hw.size
  obtain ⟨h1,h2,h3,h5,h6,h7⟩ := hr
  apply Path.branch (i := 61) (r := 3) (s := 35) (yes := 63) (no := 64) (k := 64)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4,h5,h6]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4,h5,h6]) <;> omega
  · simp [Function.update_apply,h3,h4,h5,h6] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 63) (d := 1) (op := (.add 4 6)) (k := 65) (v := i+1)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h3,h4,h5,h6] <;> omega
  · simp [Op.eval,Function.update_apply,h3,h4,h5,h6] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [Function.update_apply]
  · intro i hi; unfold Keep at hi
    simp [Function.update_apply,show i ≠ 1 by omega]
  · simp [Reg,Function.update_apply,h1,h2,h3,h5,h6,h7]
theorem branch_hi (hw : Small w C) (hr : Reg m a b c)
    (hc : c ≤ 1) (h4 : m 4 = i) (hi : i < b) (hb : b < 2^(w-1))
    (h35 : m 35 ≤ 2) (he : c < m 35) :
    Path search w C 62 65 5 m (fun z => Stays m z ∧ Reg z a i c) := by
  have hb' := hw.size
  obtain ⟨h1,h2,h3,h5,h6,h7⟩ := hr
  apply Path.branch (i := 61) (r := 3) (s := 35) (yes := 63) (no := 64) (k := 63)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4,h5,h6]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4,h5,h6]) <;> omega
  · simp [Function.update_apply,h3,h4,h5,h6] <;> first | omega | split <;> omega
  · decide
  apply Path.write (i := 62) (d := 2) (op := (.add 4 5)) (k := 65) (v := i)
  · rfl
  · simp [Keep]
  · simp [Op.safe,Function.update_apply,h3,h4,h5,h6] <;> omega
  · simp [Op.eval,Function.update_apply,h3,h4,h5,h6] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Path.stop
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [Function.update_apply]
  · intro i hi; unfold Keep at hi
    simp [Function.update_apply,show i ≠ 2 by omega]
  · simp [Reg,Function.update_apply,h1,h2,h3,h5,h6,h7]
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafBoundary
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
variable {T : Rows} {a b c h d : ℕ}
def Decision (m : Mem) (a b c i : ℕ) (test : Bool) (z : Mem) :=
  Stays m z ∧ (if test then Reg z (i+1) b c else Reg z a i c)
theorem cmp_row (hw : Small w C) (hin : Input w C m D T) (hx : Short T h)
    (hlen : (spell C D).length < 2^w) (hc : c ≤ 1) (hi : i < b) (hb : b ≤ T.length)
    (hp : Pivot m a b c i z) :
    Path search w C 1 65 (96*(D.length+h)+87) z (Decision m a b c i (Test C D T c i)) := by
  obtain ⟨f,hr,h4,h32,h33⟩ := hp
  have hheap : ∀ j ≥ 128, z j = m j := fun j hj => f.2 j (Or.inr hj)
  have hit : i < T.length := by omega
  have hp' : Tape w C z (z 32) D := by rw [h32];exact hin.1.frame hheap
  have hr' : Tape w C z (z 33) (rowDesc T i) := by rw [h33];exact (hin.2.2.2.2 _ hit).frame hheap
  have hh := hx i hit
  have hl := hin.2.2.1
  apply ((comparator hw hp' hr' hlen).extend searchSlots).bind (t := 5) (by omega)
  rintro y ⟨g,_,h35⟩
  have fg : Stays m y := f.trans ⟨g _ (by decide),fun j hj => g j (by unfold Keep at hj;omega)⟩
  have h4' := (g 4 (by decide)).trans h4
  have h35' : y 35 ≤ 2 := h35 ▸ class_bound _ _
  have test : Test C D T c i = decide (y 35 ≤ c) := by
    unfold Test PCls
    rw [clsC_val _ _ _ hp'.valid hr'.valid,h35]
  rw [test]
  by_cases he : y 35 ≤ c
  · apply (branch_lo hw (reg_id hr g) hc h4' hi (by omega) h35' he).map le_rfl
    rintro v ⟨k,hv⟩
    exact ⟨fg.trans k,by simpa [he] using hv⟩
  · apply (branch_hi hw (reg_id hr g) hc h4' hi (by omega) h35' (by omega)).map le_rfl
    rintro v ⟨k,hv⟩
    exact ⟨fg.trans k,by simpa [he] using hv⟩
theorem iteration (hw : Small w C) (hin : Input w C m D T) (hx : Short T h)
    (hlen : (spell C D).length < 2^w) (hc : c ≤ 1) (hr : Reg m a b c)
    (hab : a < b) (hb : b ≤ T.length) :
    Path search w C 65 65 (rate D.length h) m
      (Decision m a b c (a+(b-a)/2) (Test C D T c (a+(b-a)/2))) := by
  apply (midpoint hw hin hr hab hb).bind (t := 96*(D.length+h)+87) (by unfold rate;omega)
  intro z h
  exact cmp_row hw hin hx hlen hc (by omega) hb h
theorem run_interval (hw : Small w C) (hx : Short T h) (hlen : (spell C D).length < 2^w)
    (hc : c ≤ 1) (d : ℕ) :
    ∀ (a b : ℕ) (m : Mem), b-a = d → a ≤ b → b ≤ T.length →
      Input w C m D T → Reg m a b c →
      Path search w C 65 74 (rate D.length h * (bsearchC (Test C D T c) a b).2 + 3)
        m (EndSearch m c (bsearchC (Test C D T c) a b).1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b m hd hab hb hin hr
    have h1 := hr.1
    have h2 := hr.2.1
    have htl := hin.2.2.1
    by_cases he : a < b
    · let mid := a + (b-a)/2
      have hmid : a ≤ mid ∧ mid < b := by unfold mid;omega
      have step := iteration hw hin hx hlen hc hr he hb
      change Path search w C 65 65 _ m (Decision m a b c mid (Test C D T c mid)) at step
      cases hv : Test C D T c mid with
      | true =>
        rw [bsearchC_true _ _ _ he hv]
        simp only [Nat.mul_add,Nat.mul_one]
        apply step.bind (t := rate D.length h * (bsearchC (Test C D T c) (mid+1) b).2 + 3)
          (by unfold mid;omega)
        rintro z ⟨f,hz⟩
        rw [hv,if_pos rfl] at hz
        apply (ih (b-(mid+1)) (by omega) (mid+1) b z rfl (by omega) hb
          (hin.frame f.2) hz).map le_rfl
        rintro u ⟨g,hu⟩
        exact ⟨f.trans g,hu⟩
      | false =>
        rw [bsearchC_false _ _ _ he hv]
        simp only [Nat.mul_add,Nat.mul_one]
        apply step.bind (t := rate D.length h * (bsearchC (Test C D T c) a mid).2 + 3)
          (by unfold mid;omega)
        rintro z ⟨f,hz⟩
        rw [hv,if_neg (by decide)] at hz
        apply (ih (mid-a) (by omega) a mid z rfl (by omega) (by omega)
          (hin.frame f.2) hz).map le_rfl
        rintro u ⟨g,hu⟩
        exact ⟨f.trans g,hu⟩
    rw [bsearchC_nil _ _ _ he]
    apply (loop_done hw (by omega : m 1 = m 2) (by omega)).map (by simp)
    intro z hz;subst z
    exact ⟨⟨rfl,fun _ _ => rfl⟩,h1,hr.2.2⟩
theorem boundary (hw : Small w C) (hx : Short T h) (hlen : (spell C D).length < 2^w)
    (hc : c ≤ 1) (hin : Input w C m D T) (hr : Reg m 0 T.length c) :
    Path search w C 65 74 (searchBudget D.length h T.length) m
      (EndSearch m c (bsearchC (Test C D T c) 0 T.length).1) := by
  have hcnt := bsearchC_count_log (Test C D T c) 0 T.length
  rw [Nat.sub_zero] at hcnt
  apply (run_interval hw hx hlen hc _ 0 _ m rfl (Nat.zero_le _) le_rfl hin hr).map
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcnt) _) (fun _ h => h)
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafFinal
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
open S2b ErrataBuckets
variable {T : Rows} {h : ℕ} {xs : List Entry} {P : OracleProgram} {b exit : ℕ} {x : Config w}
def loIndex (p : Word) (xs : List Entry) := (clsBlk p 0 (sortRows xs)).length
def hitCount (p : Word) (xs : List Entry) := (clsBlk p 1 (sortRows xs)).length
theorem lower_index (hin : Input w C m D T) (hs : rowsOf (wordAt C) T = sortRows xs) :
    (bsearchC (Test C D T 0) 0 T.length).1 = loIndex (spell C D) xs := by
  unfold Test; rw [← zeroLoK_fst]
  exact zeroLo_val _ _ _ hin.1.valid rfl _ hin.2.valid _ hs
theorem upper_index (hin : Input w C m D T) (hs : rowsOf (wordAt C) T = sortRows xs) :
    (bsearchC (Test C D T 1) 0 T.length).1 = loIndex (spell C D) xs + hitCount (spell C D) xs := by
  unfold Test; rw [← zeroHiK_fst]
  exact zeroHi_val _ _ _ hin.1.valid rfl _ hin.2.valid _ hs
theorem leaf_path (hw : Small w C) (hin : Input w C m D T)
    (hx : Short T h) (hlen : (spell C D).length < 2^w) (hs : rowsOf (wordAt C) T = sortRows xs) :
    Path search w C 80 0 (2 * searchBudget D.length h T.length + 28) m
      (fun z => z 9 = loIndex (spell C D) xs ∧ z 10 = hitCount (spell C D) xs) := by
  let B := searchBudget D.length h T.length
  let l := loIndex (spell C D) xs
  let c := hitCount (spell C D) xs
  have hl : (sortRows xs).length = T.length := by rw [← hs];exact rowsOf_length _ _
  have hlo : l ≤ T.length := by
    unfold l loIndex clsBlk fBlk;rw [← hl];exact List.length_filter_le ..
  have hhi : l+c ≤ T.length := by
    have hh := upper_index hin hs
    unfold Test at hh
    rw [search_eq_filter_len (wordAt C) D (spell C D) hin.1.valid rfl T hin.2.valid xs hs 1] at hh
    rw [← show _ = l+c from hh,← hl]
    exact List.length_filter_le ..
  have hm := hin.2.2.1
  have hb := hw.size
  apply (begin_search hw hin.2).bind (t := 2*B+16) (by unfold B;omega)
  rintro y ⟨f,hr⟩
  have hi := hin.frame f.2
  have lrun := boundary hw hx hlen (by decide : 0 ≤ 1) hi hr
  rw [lower_index hin hs] at lrun
  apply lrun.bind (t := B+16) (by unfold B;omega)
  rintro u ⟨g,h1,h3,h5,h6,h7⟩
  have hIn := hi.frame g.2
  have hw1 : u 1 < 2^w := by change u 1 = l at h1;omega
  apply (second_search hw hIn.2 hw1 h3 h5 h6 h7).bind (t := B+5) (by omega)
  rintro v ⟨k,h9,hr'⟩
  have hrun := boundary hw hx hlen (by decide : 1 ≤ 1) (hIn.frame k) hr'
  rw [upper_index hin hs] at hrun
  apply hrun.bind (t := 5) (by unfold B;omega)
  rintro t ⟨ft,ht,h3',_,h6',_⟩
  have h9' := ft.1
  change u 1 = l at h1
  change t 1 = l+c at ht
  apply (finish_search hw (by omega : t 9 ≤ t 1) (by omega) h3' h6').map le_rfl
  rintro z ⟨hz,hy⟩
  change z 9 = l ∧ z 10 = c
  omega
theorem leaf_run (hw : Small w C) (hP : placed P b (leafCode b exit)) (hx : x.pc = b)
    (hin : Input w C (regs x) D T) (hs : rowsOf (wordAt C) T = sortRows xs)
    (hshort : Short T h) (hlen : (spell C D).length < 2^w) :
    ∃ y, Sends P C Keep x y (leafBudget D.length h T.length) [] ∧ y.pc = exit ∧
      regs y 9 = loIndex (spell C D) xs ∧ regs y 10 = hitCount (spell C D) xs := by
  have h0 : P[x.pc]? = some (.word (.jmp (addr (b+1) exit 80))) := by
    rw [hx];exact hP 0 (by simp [leafCode])
  have h1 : placed P (b+1) (program search (b+1) exit) := by
    intro i hi
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact hP (i+1) (by simp [leafCode,hi])
  let u := {x with pc := addr (b+1) exit 80}
  have hu : Sends P C Keep x u 1 [] := jump h0
  obtain ⟨y,z,hy,py,hz,h9,h10⟩ := leaf_path hw hin hshort hlen hs P _ (layout _ _ _ _ h1)
    (x := u) rfl (fun _ _ => rfl)
  exact ⟨y,(hu.chain hy).weaken (fun _ h => h) (by unfold leafBudget;omega),py,
    (hz 9 (by decide)).trans h9,(hz 10 (by decide)).trans h10⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafLink
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter S2 S2b StaticRank PairedStaticRectangles
def leafWrite (b exit : ℕ) : List Instr :=
  [.add 5 26 27,.add 9 19 9,.add 10 9 10] ++ pairCode (b+3) exit 9 10
theorem shifted_pair (o l n : ℕ) : shiftBy o (intervals l n) = intervals (o+l) n := by
  by_cases h : n = 0
  · simp [intervals,h,shiftBy]
  simp [intervals,h,shiftBy]
  omega
theorem leaf_write (C : Corpus) {b exit o l count : ℕ}
    (hp : s4b_AtO P b (leafWrite b exit)) (pc : x.pc = b)
    (hs : Stack x i j p) (ho : (x.mem 19).toNat = o)
    (hl : (x.mem 9).toNat = l) (hc : (x.mem 10).toNat = count)
    (fit : o+l+count < 2^(w-1)) :
    ∃ y, Runs P C x y 9 (encode (shiftBy o (intervals l count))) ∧
      y.pc = exit ∧ Protected kept x y := by
  have hc0 : P[x.pc]? = some (.word (.add 5 26 27)) := by
    rw [pc];exact hp 0 (by simp [leafWrite])
  obtain ⟨u,hu,pu,mu,fu⟩ := copy (x := x) C hc0 hs.zero
  have hc1 : P[u.pc]? = some (.word (.add 9 19 9)) := by
    rw [pu,pc];exact hp 1 (by simp [leafWrite])
  obtain ⟨v,hv,pv,mv,fv⟩ := add (x := u) C hc1
  have hc2 : P[v.pc]? = some (.word (.add 10 9 10)) := by
    rw [pv,pu,pc];exact hp 2 (by simp [leafWrite])
  obtain ⟨z,hz,pz,mz,fz⟩ := add (x := v) C hc2
  have hw := s4b_pow_half hs.1.2.2.2
  have lo : (z.mem 9).toNat = o+l := by
    rw [fz 9 (by decide),mv,fu 19 (by decide),fu 9 (by decide),
      MachineLemmas.toNat_add_of_lt _ _ (by rw [ho,hl];omega),ho,hl]
  have hi : (z.mem 10).toNat = o+l+count := by
    have t := lo
    rw [fz 9 (by decide)] at t
    rw [mz,fv 10 (by decide),fu 10 (by decide),
      MachineLemmas.toNat_add_of_lt _ _ (by rw [t,hc];omega),t,hc]
  have one : (z.mem 5).toNat = 1 := by
    rw [fz 5 (by decide),fv 5 (by decide),mu,hs.one]
  have hp' : s4b_AtO P (b+3) (pairCode (b+3) exit 9 10) :=
    at_right (u := [.add 5 26 27,.add 9 19 9,.add 10 9 10]) hp
  obtain ⟨y,hy,py⟩ := pair_run (x := z) C hp' (by rw [pz,pv,pu,pc]) hs.1.2.2.2
    (by decide) (by decide) one (by omega) (by omega)
  rw [hi,lo,Nat.add_sub_cancel_left] at hy
  rw [shifted_pair]
  refine ⟨y,((hu.emptyLeft hv).emptyLeft hz).emptyLeft
    (hy.weaken (fun _ h => False.elim h) le_rfl),py,?_⟩
  intro a ha
  simp [kept] at ha
  rw [hy.last.2 a (by unfold keepPair;omega),fz a (by omega),fv a (by omega),fu a (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter S2 S2b StaticRank PairedStaticRectangles
def lowerRank (pat : Word) (db : List Entry) := (clsBlk pat 0 (sortRows db)).length
def matchCount (pat : Word) (db : List Entry) := (clsBlk pat 1 (sortRows db)).length
theorem leaf_bound (pat : Word) (db : List Entry) (tabs : Tables)
    (present : db ≠ [] → zeroLabD db ∈ tabs) :
    locate (zeroLabD db) tabs + lowerRank pat db + matchCount pat db ≤ tabs.flatten.length := by
  by_cases he : db = []
  · subst db
    clear present
    have : locate [] tabs ≤ tabs.flatten.length := by
      induction tabs with
      | nil => exact le_rfl
      | cons l ls ih =>
        simp only [locate,List.flatten_cons,List.length_append];split <;> omega
    have h0 := List.Perm.eq_nil (sortRows_perm [])
    simpa [zeroLabD,lowerRank,matchCount,h0,clsBlk,fBlk] using this
  obtain ⟨pre,post,hp,ho⟩ := locate_decomp tabs _ (present he)
  have hs := split3_cls pat (sortRows db)
    ((sortRows_pairwise db).imp (fun h => cls_mono pat _ _ h))
  have ht := congrArg List.length hs
  simp only [List.length_append] at ht
  rw [hp,ho,List.length_append,List.length_append]
  unfold zeroLabD matchCount lowerRank
  rw [List.length_map];omega
theorem leaf_output (C : Corpus) {b exit : ℕ} (tabs : Tables) (edit : Bool)
    (pat : Word) (db : List Entry)
    (present : db ≠ [] → zeroLabD db ∈ tabs) (fit : tabs.flatten.length < 2^(w-1))
    (hp : s4b_AtO P b (leafWrite b exit)) (pc : x.pc = b)
    (hs : Stack x i j p) (ho : (x.mem 19).toNat = locate (zeroLabD db) tabs)
    (hl : (x.mem 9).toNat = lowerRank pat db) (hc : (x.mem 10).toNat = matchCount pat db) :
    ∃ y, Runs P C x y 9 (localWords tabs edit (0,pat,db)) ∧
      y.pc = exit ∧ Protected kept x y := by
  obtain ⟨y,hy,py,fy⟩ := leaf_write C hp pc hs ho hl hc
    ((leaf_bound pat db tabs present).trans_lt fit)
  refine ⟨y,?_,py,fy⟩
  by_cases h : db = []
  · subst db
    have h0 := List.Perm.eq_nil (sortRows_perm [])
    simpa [localWords,wire,first,exactLayer,emit,blank,lowerRank,matchCount,h0,clsBlk,fBlk,intervals,shiftBy] using hy
  · simpa only [localWords,wire,first,exactLayer,if_neg h,emit,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,zeroEmitD,lowerRank,matchCount] using hy
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter S2 S2b StaticRank PairedStaticRectangles
open Leaf ErrataCosts DescLCE
theorem leaf_link (C : Corpus) {b emitPC exit h : ℕ} (tabs : Tables) (edit : Bool)
    (D : Desc) (T : Rows) (db : List Entry)
    (hw : Small w C) (hP : placed P b (leafCode b emitPC)) (pc : x.pc = b)
    (hin : Input w C (regs x) D T) (hs : rowsOf (wordAt C) T = sortRows db)
    (hshort : Short T h) (hlen : (spell C D).length < 2^w)
    (present : db ≠ [] → zeroLabD db ∈ tabs) (fit : tabs.flatten.length < 2^(w-1))
    (hp : s4b_AtO P emitPC (leafWrite emitPC exit)) (stack : Stack x i j p)
    (ho : (x.mem 19).toNat = locate (zeroLabD db) tabs) :
    ∃ y, Runs P C x y (leafBudget D.length h T.length + 9)
      (localWords tabs edit (0,spell C D,db)) ∧ y.pc = exit ∧ Protected kept x y := by
  obtain ⟨u,hu,pu,low,cnt⟩ := leaf_run hw hP pc hin hs hshort hlen
  have fu : Protected kept x u := by
    intro z hz
    apply hu.last.2
    simp [kept] at hz
    unfold Keep;omega
  obtain ⟨y,hy,py,fy⟩ := leaf_output C tabs edit (spell C D) db present fit hp pu
    (fu.stack stack) (by rw [fu 19 (by simp [kept]),ho]) low cnt
  have h : Runs P C x u (leafBudget D.length h T.length) [] := hu.weaken (fun _ e => e.elim) le_rfl
  exact ⟨y,h.emptyLeft hy,py,fu.join fy⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- DispatchPick
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
open GroupRouting
open MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles
def Ticket.read (r p : Word) (t : Ticket) : Request :=
  let d := lcp r p
  let h := p.take d
  let x := (r.drop d).headD 0
  (t.k,(match t.op with
    | 0 => p
    | 1 => p.drop d
    | 2 => (p.drop d).tail
    | 3 => h ++ (p.drop d).tail
    | 4 => h ++ x::(p.drop d)
    | _ => h ++ x::(p.drop d).tail),t.rows)
theorem tieRows_read (bs : List Bucket) (q : ℕ) (tree : Tree) :
    tieRows bs (route q tree) = dropRows q (middle bs (route q tree)) := by
  induction tree with
  | empty => rfl
  | node a t b ia ib =>
    rw [route]
    split
    · exact ia
    split
    · exact ib
    · have e : q = t.1 := by omega
      subst q
      simp [tieRows,middle,grouped]
theorem prior_read (edit : Bool) (k : ℕ) (db : List Entry) (g : Route) (p : Word) :
    (prior edit k db g).map (Ticket.read (ref db) p) =
      (g.lower.map fun t => (p,expand edit (ref db) (grouped (groups db) (members t)))).map
        (fun s => (k,s)) := by
  simp only [prior,List.map_map];rfl
theorem later_read (edit : Bool) (k : ℕ) (db : List Entry) (g : Route) (p : Word)
    {a x : ℕ} {as xs : Word} (hr : (ref db).drop (cut db p) = a::as)
    (hp : p.drop (cut db p) = x::xs) :
    (later edit k db g).map (Ticket.read (ref db) p) =
      (g.upper.flatMap fun t => (pc edit (ref db) p).map fun v =>
        (v,grouped (groups db) (members t))).map (fun s => (k,s)) := by
  unfold cut at hr hp
  cases edit <;> simp [later,List.map_flatMap,pc,patterns,HammingDispatch.corrected,
    Ticket.read,hr,hp,pieceRows,Function.comp_def]
theorem inner_read (edit : Bool) (k : ℕ) (bs : List Bucket) (zs : List Piece) (r p : Word)
    {x : ℕ} {xs : Word} (hp : p.drop (lcp r p) = x::xs) :
    (innerSide edit k bs zs).map (Ticket.read r p) =
    (side edit x xs bs zs).map (fun s => (k,s)) := by
  cases edit <;> simp [innerSide,List.map_flatMap,side,misses,Ticket.read,hp,Function.comp_def]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
open GroupRouting
open MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles
def menu (edit : Bool) (k : ℕ) (db : List Entry) (p : Word) :=
  if db = [] then []
  else
    let endP := decide (cut db p = p.length)
    let endR := decide (cut db p = (ref db).length)
    let bs := bins tag (terminalRows db)
    outerMenu edit k db (outer db p) endP endR ++
      if !endP && endR then
        innerTickets edit k bs (ErrataBuckets.splitAt bs ((p.drop (cut db p)).headD 0 + 1))
      else []
theorem menu_read (edit : Bool) (k : ℕ) (db : List Entry) (p : Word) :
    (menu edit k db p).map (Ticket.read (ref db) p) = siblings edit (k+1,p,db) := by
  by_cases empty : db = []
  · simp [menu,siblings,empty]
  have eq : tieRows (groups db) (outer db p) = dropRows (cut db p) (eqRows db p) :=
    tieRows_read _ _ _
  have cut_def : cut db p = lcp (ref db) p := rfl
  have le := cut_right db p
  have lr := cut_left db p
  simp only [menu,siblings,if_neg empty,outerMenu,lower,outside,children,List.map_append,prior_read]
  simp only [← cut_def]
  cases hp : p.drop (cut db p) with
  | nil =>
    have h : cut db p = p.length := by
      have := congrArg List.length hp
      rw [List.length_drop,List.length_nil] at this;omega
    simp only [tie,hp,decide_eq_true h,if_pos h]
    simp [Ticket.read,← cut_def,hp]
  | cons x xs =>
    have h : cut db p ≠ p.length := by
      have := congrArg List.length hp
      rw [List.length_drop,List.length_cons] at this;omega
    by_cases e : cut db p = (ref db).length
    · simp only [tie,hp,decide_eq_true e,decide_eq_false h,if_pos e,if_neg h]
      simp [innerTickets,NextLetter.dispatch,inner_read edit k _ _ (ref db) p hp,Ticket.read,
        ← cut_def,hp,List.map_append]
      intro z hz
      cases edit <;> simp [pc,patterns,HammingDispatch.corrected,← cut_def,e]
    · obtain ⟨a,as,ha⟩ : ∃ a as, (ref db).drop (cut db p) = a::as := by
        apply List.exists_cons_of_ne_nil
        intro hnil
        have := congrArg List.length hnil
        rw [List.length_drop,List.length_nil] at this;omega
      simp only [tie,hp,decide_eq_false e,decide_eq_false h,if_neg e,if_neg h]
      simp [later_read edit k db _ p ha hp,Ticket.read,← cut_def,hp,eq]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter
open GroupRouting
open MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles
variable {w p q b exit : ℕ} {m : ℕ → BitVec w} {P : OracleProgram}
theorem routeTape_size (w p : ℕ) (f : AddressBook) (t : Tree) :
    (routeTape w p f t).length = slots (annotate t) := by
  induction t generalizing p f with
  | empty => rfl
  | node a i c ia ic =>
    rw [routeTape,List.length_append,List.length_append,ia,ic];rfl
theorem route_exec (C : Corpus) (hP : s4b_AtO P b (loop b exit))
    (hw : 1 ≤ w) (hq : q < 2^(w-1)) (f : AddressBook) (t : Tree)
    (hp : 128 ≤ p) (hs : p+slots (annotate t) ≤ 2^w)
    (hk : SmallKeys w (annotate t)) (hx : Tape m p (routeTape w p f t)) :
    ContinueAt P C b q p m (9*(route q t).steps+7)
      (Goal exit (f (route q t)).1 (f (route q t)).2) := by
  induction t generalizing p f with
  | empty =>
    rw [annotate,slots] at hs
    rw [routeTape] at hx
    have hg := empty_record (q := q) C hP hp (by omega) (key_msb hw _ (hx 0 (by simp)))
    rw [hx 1 (by simp),hx 2 (by simp)] at hg
    exact hg
  | node a i c ia ic =>
    rw [annotate,slots] at hs
    rw [routeTape] at hx
    obtain ⟨hl,hr⟩ := hx.split
    obtain ⟨hdr,ha⟩ := hl.split
    rw [List.length_append,routeTape_size,← Nat.add_assoc] at hr
    obtain ⟨ht,hka,hkc⟩ := hk
    let d := if q < i.1 then (route q a).steps else if i.1 < q then (route q c).steps else 0
    have eq : (route q (.node a i c)).steps = d+1 := by
      unfold d
      rw [route]
      split <;> simp_all only [if_pos,if_neg] <;> split <;> rfl
    rw [eq,show 9*(d+1)+7 = 9*d+7+9 by omega]
    have key : (m p).toNat = i.1 := hdr 0 (by simp)
    apply node_step C hP hw hq hp (by omega) (key.trans_lt ht) (by omega)
    · intro h
      rw [key] at h
      rw [hdr 3 (by simp),route,if_pos h]
      simp only [d,if_pos h]
      exact ia (f ∘ lesser i c) (by simp;omega) (by simp;omega) hka ha
    · intro h
      rw [key] at h
      rw [hdr 4 (by simp),route,if_neg (not_lt.mpr h.le),if_pos h]
      simp only [d,if_neg (not_lt.mpr h.le),if_pos h]
      exact ic (f ∘ greater a i) (by simp;omega) (by simp;omega) hkc hr
    · intro h
      rw [key] at h
      rw [route,if_neg (not_lt.mpr h.ge),if_neg (not_lt.mpr h.le),
        hdr 1 (by simp),hdr 2 (by simp)]
      rfl
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit done a l : ℕ}
def Picked (f : Link) (t : Ticket) (x : Config w) :=
  (x.mem 22).toNat = t.op ∧ (x.mem 23).toNat = (f t).1 ∧ (x.mem 24).toNat = (f t).2
theorem Records.get {xs : List Ticket} {f : Link} {m : ℕ → BitVec w} {t : Ticket}
    (h : Records f xs m a) (hx : xs[i]? = some t) :
    128 ≤ a+3*i ∧ a+3*i+2 < 2^w ∧ Tape m (a+3*i) (triplet f t) := by
  induction xs generalizing i a with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨ha,hb,hs⟩ := h
    rw [List.length_cons] at hb
    rw [List.flatMap_cons] at hs
    obtain ⟨hd,ht⟩ := hs.split
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
      subst t;exact ⟨by omega,by omega,hd⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hx
      rw [show a+3*(i+1) = a+3+3*i by omega]
      exact ih (a := a+3) ⟨by omega,by omega,ht⟩ hx
def fetch (exit : ℕ) : List Instr :=
  [.add 1 14 14, .add 1 1 14, .add 1 9 1, .load 22 1, .add 1 1 26, .load 23 1, .add 1 1 26, .load 24 1, .jmp exit]
theorem fetch_run (C : Corpus) {xs : List Ticket} {f : Link} {t : Ticket}
    (hp : s4b_AtO P b (fetch exit)) (pc : x.pc = b)
    (hr : Records f xs x.mem a) (hx : xs[i]? = some t)
    (hb : (x.mem 9).toNat = a) (hi : (x.mem 14).toNat = i) (hone : (x.mem 26).toNat = 1) :
    ∃ y, Runs P C x y 9 [] ∧ y.pc = exit ∧ Picked f t y ∧ Protected (30::31::33::34::kept) x y := by
  obtain ⟨lo,fit,rec⟩ := hr.get hx
  have h0 : P[x.pc]? = some (.word (.add 1 14 14)) := by
    rw [pc];exact hp 0 (by simp [fetch])
  obtain ⟨v0,r0,p0,m0,f0⟩ := add (x := x) C h0
  have a0 : (v0.mem 1).toNat = 2*i := by
    rw [m0,MachineLemmas.toNat_add_of_lt _ _ (by rw [hi];omega),hi] <;> omega
  have h1 : P[v0.pc]? = some (.word (.add 1 1 14)) := by
    rw [p0, pc];exact hp 1 (by simp [fetch])
  obtain ⟨v1,r1,p1,m1,f1⟩ := add (x := v0) C h1
  rw [f0 14 (by decide)] at m1
  have a1 : (v1.mem 1).toNat = 3*i := by
    rw [m1,MachineLemmas.toNat_add_of_lt _ _ (by rw [a0, hi];omega),a0, hi] <;> omega
  have h2 : P[v1.pc]? = some (.word (.add 1 9 1)) := by
    rw [p1, p0, pc];exact hp 2 (by simp [fetch])
  obtain ⟨v2,r2,p2,m2,f2⟩ := add (x := v1) C h2
  rw [f1 9 (by decide), f0 9 (by decide)] at m2
  have a2 : (v2.mem 1).toNat = a+3*i := by
    rw [m2,MachineLemmas.toNat_add_of_lt _ _ (by rw [a1, hb];omega),a1, hb] <;> omega
  have h3 : P[v2.pc]? = some (.word (.load 22 1)) := by
    rw [p2, p1, p0, pc];exact hp 3 (by simp [fetch])
  obtain ⟨v3,r3,p3,m3,f3⟩ := load (x := v2) C h3
  rw [a2,f2 (a+3*i) (by omega), f1 (a+3*i) (by omega), f0 (a+3*i) (by omega)] at m3
  have h4 : P[v3.pc]? = some (.word (.add 1 1 26)) := by
    rw [p3, p2, p1, p0, pc];exact hp 4 (by simp [fetch])
  obtain ⟨v4,r4,p4,m4,f4⟩ := add (x := v3) C h4
  rw [f3 26 (by decide), f2 26 (by decide), f1 26 (by decide), f0 26 (by decide)] at m4
  have a4 : (v4.mem 1).toNat = a+3*i+1 := by
    rw [m4, f3 1 (by decide),MachineLemmas.toNat_add_of_lt _ _ (by rw [a2, hone];omega),a2, hone] <;> omega
  have h5 : P[v4.pc]? = some (.word (.load 23 1)) := by
    rw [p4, p3, p2, p1, p0, pc];exact hp 5 (by simp [fetch])
  obtain ⟨v5,r5,p5,m5,f5⟩ := load (x := v4) C h5
  rw [a4,f4 (a+3*i+1) (by omega), f3 (a+3*i+1) (by omega), f2 (a+3*i+1) (by omega), f1 (a+3*i+1) (by omega), f0 (a+3*i+1) (by omega)] at m5
  have h6 : P[v5.pc]? = some (.word (.add 1 1 26)) := by
    rw [p5, p4, p3, p2, p1, p0, pc];exact hp 6 (by simp [fetch])
  obtain ⟨v6,r6,p6,m6,f6⟩ := add (x := v5) C h6
  rw [f5 26 (by decide), f4 26 (by decide), f3 26 (by decide), f2 26 (by decide), f1 26 (by decide), f0 26 (by decide)] at m6
  have a6 : (v6.mem 1).toNat = a+3*i+2 := by
    rw [m6, f5 1 (by decide),MachineLemmas.toNat_add_of_lt _ _ (by rw [a4, hone];omega),a4, hone] <;> omega
  have h7 : P[v6.pc]? = some (.word (.load 24 1)) := by
    rw [p6, p5, p4, p3, p2, p1, p0, pc];exact hp 7 (by simp [fetch])
  obtain ⟨v7,r7,p7,m7,f7⟩ := load (x := v6) C h7
  rw [a6,f6 (a+3*i+2) (by omega), f5 (a+3*i+2) (by omega), f4 (a+3*i+2) (by omega), f3 (a+3*i+2) (by omega), f2 (a+3*i+2) (by omega), f1 (a+3*i+2) (by omega), f0 (a+3*i+2) (by omega)] at m7
  have h8 : P[v7.pc]? = some (.word (.jmp exit)) := by
    rw [p7, p6, p5, p4, p3, p2, p1, p0, pc];exact hp 8 (by simp [fetch])
  have go := jmp (x := v7) C h8
  refine ⟨_,(((((((r0.emptyLeft r1).emptyLeft r2).emptyLeft r3).emptyLeft r4).emptyLeft r5).emptyLeft r6).emptyLeft r7).emptyLeft go,rfl,?_,?_⟩
  · change Picked f t v7
    unfold Picked
    rw [f7 22 (by decide), f6 22 (by decide), f5 22 (by decide), f4 22 (by decide), m3]
    rw [f7 23 (by decide), f6 23 (by decide), m5]
    rw [m7]
    exact ⟨rec 0 (by simp [triplet]),rec 1 (by simp [triplet]),rec 2 (by simp [triplet])⟩
  · intro z hz
    change v7.mem z = x.mem z
    simp [kept] at hz
    rw [f7 z (by omega), f6 z (by omega), f5 z (by omega), f4 z (by omega), f3 z (by omega), f2 z (by omega), f1 z (by omega), f0 z (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit done a l : ℕ}
def chooseCode (b exit done : ℕ) : List Instr :=
  [.sub 3 14 10,.bltz 3 (b+4),.add 14 3 27,.jmp done] ++ fetch exit
def Chosen (f : Link) (xs : List Ticket) (index exit done : ℕ) (y : Config w) :=
  match xs[index]? with
  | some t => y.pc = exit ∧ Picked f t y
  | none => y.pc = done ∧ (y.mem 14).toNat = index-xs.length
theorem choose_run (C : Corpus) {xs : List Ticket} {f : Link}
    (hp : s4b_AtO P b (chooseCode b exit done)) (pc : x.pc = b)
    (hr : Records f xs x.mem a) (hs : Stack x j p q)
    (hb : (x.mem 9).toNat = a) (hi : (x.mem 14).toNat = i) (hc : (x.mem 10).toNat = xs.length)
    (fi : i < 2^(w-1)) (fc : xs.length < 2^(w-1)) :
    ∃ y, Runs P C x y 11 [] ∧ Chosen f xs i exit done y ∧ Protected (30::31::33::34::kept) x y := by
  obtain ⟨u,hu,pu,mu,fu⟩ := sub (x := x) (P := P) (r := 3) (i := 14) (j := 10) C
    (by rw [pc];exact hp 0 (by simp [chooseCode]))
  have h1 : P[u.pc]? = some (.word (.bltz 3 (b+4))) := by
    rw [pu,pc];exact hp 1 (by simp [chooseCode])
  have frame : Protected (30::31::33::34::kept) x u := by intro z hz;simp [kept] at hz;exact fu z (by omega)
  by_cases lt : i < xs.length
  · let v := {u with pc := b+4}
    have hv : Runs P C u v 1 [] := ofMoves (takeMove C h1 (by
      rw [mu];exact s4b_msb_sub_lt _ _ hs.1.2.2.2 (by omega) (by omega)))
    have code : s4b_AtO P (b+4) (fetch exit) :=
      at_right (u := [.sub 3 14 10,.bltz 3 (b+4),.add 14 3 27,.jmp done]) hp
    have record : Records f xs v.mem a := by
      refine ⟨hr.1,hr.2.1,?_⟩
      intro z hz
      change (u.mem (a+z)).toNat = _
      have := hr.1
      rw [fu _ (by omega)];exact hr.2.2 z hz
    have hv9 : (v.mem 9).toNat = a := by change (u.mem 9).toNat = _;rw [fu _ (by decide),hb]
    have hv14 : (v.mem 14).toNat = i := by change (u.mem 14).toNat = _;rw [fu _ (by decide),hi]
    have picked := List.getElem?_eq_getElem lt
    obtain ⟨y,hy,py,pick,fy⟩ := fetch_run (x := v) C code rfl record picked hv9 hv14 (frame.stack hs).one
    exact ⟨y,(hu.emptyLeft hv).emptyLeft hy,by rw [Chosen,picked];exact ⟨py,pick⟩,frame.join fy⟩
  · let v := {u with pc := u.pc+1}
    have hv : Runs P C u v 1 [] := ofMoves (fallMove C h1 (by
      rw [mu];exact s4b_msb_sub_ge _ _ (by omega) (by omega)))
    have h2 : P[v.pc]? = some (.word (.add 14 3 27)) := by
      change P[u.pc+1]? = _
      rw [pu,pc];exact hp 2 (by simp [chooseCode])
    obtain ⟨z,hz,pz,mz,fz⟩ := copy (x := v) C h2 (frame.stack hs).zero
    have h3 : P[z.pc]? = some (.word (.jmp done)) := by
      rw [pz];change P[u.pc+1+1]? = _
      rw [pu,pc];exact hp 3 (by simp [chooseCode])
    have jump := jmp (x := z) C h3
    refine ⟨_,(((hu.emptyLeft hv).emptyLeft hz).emptyLeft jump).weaken (by decide),?_,?_⟩
    · rw [Chosen,List.getElem?_eq_none (by omega)]
      refine ⟨rfl,?_⟩
      change (z.mem 14).toNat = _
      rw [mz];change (u.mem 3).toNat = _
      rw [mu,MachineLemmas.toNat_sub_of_le _ _ (by omega),hi,hc]
    · intro l hl
      change z.mem l = _
      rw [fz l (by simp [kept] at hl;omega)]
      exact frame l hl
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
open StaticRank
variable {b exit done a l : ℕ}
def pickCode (b exit done : ℕ) := loop b (b+17) ++ chooseCode (b+17) exit done
theorem pick_run (C : Corpus) {tree : Tree} {f : Link} {pos : Route → ℕ} {dir : Directory}
    (hp : s4b_AtO P b (pickCode b exit done)) (pc : x.pc = b)
    (image : Router w a x.mem tree f pos dir)
    (hs : Stack x j p n) (hr : Ready x.mem q x) (ha : (x.mem 1).toNat = a)
    (hi : (x.mem 14).toNat = i) (fi : i < 2^(w-1)) (fq : q < 2^(w-1)) :
    ∃ y, Runs P C x y (9*(route q tree).steps+18) [] ∧
      Chosen f (dir (route q tree)) i exit done y ∧ Protected (30::31::33::34::kept) x y := by
  obtain ⟨lo,fit,small,tape,records⟩ := image
  have code : s4b_AtO P b (loop b (b+17)) := at_left hp
  obtain ⟨u,hu,pu,addr,count⟩ :=
    (route_exec C code hs.1.2.2.2 fq _ tree lo fit small tape x pc hr ha).sends
  have keep : Protected (30::31::33::34::kept) x u := by
    intro z hz
    apply hu.last.2
    simp [kept] at hz
    unfold protectedCell;omega
  have cc : s4b_AtO P (b+17) (chooseCode (b+17) exit done) :=
    at_right (u := loop b (b+17)) hp
  obtain ⟨base,last,loaded⟩ := records q
  have loaded' : Records f (dir (route q tree)) u.mem (pos (route q tree)) := by
    refine ⟨base,last,?_⟩
    intro z hz
    rw [keep _ (by right;omega)]
    exact loaded z hz
  have size := s4b_pow_half hs.1.2.2.2
  obtain ⟨v,hv,pv,fv⟩ := choose_run C cc pu loaded' (keep.stack hs) addr
    (by rw [hu.last.2 14 (by simp [protectedCell]),hi]) count fi (by omega)
  have hu' : Runs P C x u (9*(route q tree).steps+7) [] :=
    hu.weaken (fun _ e => e.elim) le_rfl
  exact ⟨v,hu'.emptyLeft hv,pv,keep.join fv⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- DispatchPrimary
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter S2 S2b StaticRank
open ErrataCosts DescLCE
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {b exit : ℕ}
def cmpSetup : List Instr := [.add 32 17 27,.add 33 30 27]
theorem cmp_setup (C : Corpus) (hp : s4b_AtO P b cmpSetup) (pc : x.pc = b)
    (zero : x.mem 27 = 0) :
    ∃ y, Runs P C x y 2 [] ∧ y.pc = b+2 ∧ y.mem 32 = x.mem 17 ∧ y.mem 33 = x.mem 30 ∧
      ∀ i, i ≠ 32 → i ≠ 33 → y.mem i = x.mem i := by
  obtain ⟨u,hu,pu,mu,fu⟩ := copy (x := x) (P := P) (r := 32) (i := 17) C
    (by rw [pc];exact hp 0 (by simp [cmpSetup])) zero
  obtain ⟨y,hy,py,my,fy⟩ := copy (x := u) (P := P) (r := 33) (i := 30) C
    (by rw [pu,pc];exact hp 1 (by simp [cmpSetup])) (by rw [fu _ (by decide),zero])
  exact ⟨y,hu.emptyLeft hy,by rw [py,pu,pc],by rw [fy _ (by decide),mu],
    by rw [my,fu _ (by decide)],fun z h g => (fy z g).trans (fu z h)⟩
def Classified (db : List Entry) (pat : Word) (y : Config w) :=
  (y.mem 34).toNat = cut db pat ∧ (y.mem 35).toNat ≤ 2 ∧
    ((y.mem 35).toNat = 1 ↔ cut db pat = pat.length)
theorem classified_run {D E : Desc} {db : List Entry} (hw : Leaf.Small w C)
    (start : s4b_AtO P b cmpSetup) (hp : placed P (b+2) (Leaf.cmpCode (b+2) exit))
    (pc : x.pc = b) (zero : x.mem 27 = 0)
    (queryTape : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 17) D)
    (refTape : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 30) E)
    (href : Leaf.spell C E = ref db) (hl : (Leaf.spell C D).length < 2^w) :
    ∃ y, Runs P C x y (96*(D.length+E.length)+86) [] ∧ y.pc = exit ∧
      Classified db (Leaf.spell C D) y ∧ Protected (30::kept) x y := by
  obtain ⟨u,hu,pu,up,ur,fu⟩ := cmp_setup C start pc zero
  have same : ∀ i ≥ 128, Leaf.regs u i = Leaf.regs x i := by
    intro i hi;unfold Leaf.regs;rw [fu _ (by omega) (by omega)]
  have tape1 := queryTape.frame same
  have tape2 := refTape.frame same
  rw [show Leaf.regs x 17 = Leaf.regs u 32 by unfold Leaf.regs;rw [up]] at tape1
  rw [show Leaf.regs x 30 = Leaf.regs u 33 by unfold Leaf.regs;rw [ur]] at tape2
  obtain ⟨y,hy,py,fy,low,cls⟩ := Leaf.cmp_run hw hp pu tape1 tape2 hl
  rw [href] at low cls
  have hy' : Runs P C u y (96*(D.length+E.length)+84) [] :=
    hy.weaken (fun _ h => h.elim) le_rfl
  refine ⟨y,(hu.emptyLeft hy').weaken (by omega),py,?_,?_⟩
  · change Leaf.regs y 34 = _ ∧ Leaf.regs y 35 ≤ _ ∧ (Leaf.regs y 35 = _ ↔ _)
    rw [low,cls,ad_lcp_comm,cut]
    refine ⟨rfl,?_,?_⟩
    · unfold clsW;split <;> try split
      all_goals decide
    · rw [ad_lcp_comm (ref db),← isPreW_iff_lcp]
      unfold clsW;split <;> simp_all only [if_pos,if_neg] <;> split <;> simp_all
  · intro i hi
    simp [kept] at hi
    rw [fy i (by omega) (by omega),fu i (by omega) (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
def test (a c yes no : ℕ) : List Instr :=
  [.sub 3 a c,.bltz 3 yes,.jmp no]
def Same (x y : Config w) := ∀ i, i ≠ 3 → y.mem i = x.mem i
theorem test_run (C : Corpus) (hp : s4b_AtO P b (test i j yes no)) (pc : x.pc = b)
    (hw : 1 ≤ w) (hi : (x.mem i).toNat < 2^(w-1)) (hj : (x.mem j).toNat < 2^(w-1)) :
    ∃ y, Runs P C x y 3 [] ∧ y.pc = (if (x.mem i).toNat < (x.mem j).toNat then yes else no)
       ∧ Same x y := by
  obtain ⟨u,hu,pu,mu,fu⟩ := sub (x := x) (P := P) (r := 3) (i := i) (j := j) C
    (by rw [pc];exact hp 0 (by simp [test]))
  have h1 : P[u.pc]? = some (.word (.bltz 3 yes)) := by
    rw [pu,pc];exact hp 1 (by simp [test])
  split
  · rename_i lt
    have hv := ofMoves (takeMove (x := u) C h1 (by rw [mu];exact s4b_msb_sub_lt _ _ hw lt hj))
    exact ⟨_,(hu.emptyLeft hv).weaken (by decide),rfl,fu⟩
  · rename_i lt
    let v := {u with pc := u.pc+1}
    have hv : Runs P C u v 1 [] := ofMoves (fallMove C h1 (by
      rw [mu];exact s4b_msb_sub_ge _ _ (Nat.le_of_not_gt lt) hi))
    have h2 : P[v.pc]? = some (.word (.jmp no)) := by
      change P[u.pc+1]? = _
      rw [pu,pc];exact hp 2 (by simp [test])
    exact ⟨_,(hu.emptyLeft hv).emptyLeft (jmp (x := v) C h2),rfl,fu⟩
def byClass (b hit skip : ℕ) :=
  test 35 26 skip (b+3) ++ test 26 35 skip hit
theorem byClass_run (C : Corpus) {db : List Entry} {pat : Word}
    (hp : s4b_AtO P b (byClass b yes no)) (pc : x.pc = b)
    (hs : Stack x p q n) (cls : Classified db pat x) :
    ∃ y, Runs P C x y 6 [] ∧ y.pc = (if cut db pat = pat.length then yes else no) ∧ Same x y := by
  have cap := hs.1.2.2.1
  have lo := hs.2.2.1
  have lower := hs.lo
  have hi := cls.2.1
  have one := hs.one
  obtain ⟨u,hu,pu,fu⟩ := test_run C (at_left (v := test 26 35 no yes)
    (u := test 35 26 no (b+3)) hp) pc hs.1.2.2.2 (by omega) (by omega)
  split at pu
  · rw [if_neg (by rw [← cls.2.2];omega)]
    exact ⟨u,hu.weaken (by decide),pu,fu⟩
  obtain ⟨y,hy,py,fy⟩ := test_run C (at_right (u := test 35 26 no (b+3))
    (v := test 26 35 no yes) hp) pu hs.1.2.2.2
    (by rw [fu 26 (by decide)];omega) (by rw [fu 35 (by decide)];omega)
  rw [fu 26 (by decide),fu 35 (by decide),one] at py
  refine ⟨y,hu.emptyLeft hy,?_,fun i h => (fy i h).trans (fu i h)⟩
  have := cls.2.2;rw [py];split <;> split <;> first | rfl | omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
def prepare : List Instr :=
  [.add 2 34 27, .add 5 26 27, .add 6 5 5, .add 7 6 5, .add 8 6 6, .add 11 34 27, .load 12 18, .add 12 19 12, .add 1 18 26, .load 1 1]
theorem prepare_run (C : Corpus) {addr ptr off : ℕ} {db : List Entry} {pat : Word}
    (hp : s4b_AtO P b prepare) (pc : x.pc = b)
    (hs : Stack x i j p) (cls : Classified db pat x) (hit : cut db pat = pat.length)
    (ha : (x.mem 18).toNat = addr) (lo : 128 ≤ addr) (fit : addr+1 < 2^w)
    (ho : (x.mem 19).toNat = off) (bound : off + db.length < 2^(w-1))
    (size : (x.mem addr).toNat = db.length) (pointer : (x.mem (addr+1)).toNat = ptr) :
    ∃ y, Runs P C x y 10 [] ∧ y.pc = b+10 ∧ Ready y.mem (cut db pat) y ∧
      (y.mem 1).toNat = ptr ∧ (y.mem 11).toNat = pat.length ∧
      (y.mem 12).toNat = off+db.length ∧ Protected kept x y := by
  have one := hs.one
  have zero := hs.zero
  have lcp := cls.1
  have half := s4b_pow_half hs.1.2.2.2
  have h0 : P[x.pc]? = some (.word (.add 2 34 27)) := by
    rw [pc];exact hp 0 (by simp [prepare])
  obtain ⟨v0,r0,p0,m0,f0⟩ := add (x := x) C h0
  have a0 : (v0.mem 2).toNat = cut db pat := by
    simp [m0,zero,lcp]
  have h1 : P[v0.pc]? = some (.word (.add 5 26 27)) := by
    rw [p0, pc];exact hp 1 (by simp [prepare])
  obtain ⟨v1,r1,p1,m1,f1⟩ := add (x := v0) C h1
  rw [f0 26 (by decide)] at m1
  rw [f0 27 (by decide)] at m1
  have a1 : (v1.mem 5).toNat = 1 := by
    simp [m1,zero,one]
  have h2 : P[v1.pc]? = some (.word (.add 6 5 5)) := by
    rw [p1, p0, pc];exact hp 2 (by simp [prepare])
  obtain ⟨v2,r2,p2,m2,f2⟩ := add (x := v1) C h2
  have a2 : (v2.mem 6).toNat = 2 := by
    rw [m2,MachineLemmas.toNat_add_of_lt _ _ (by rw [a1];omega),a1]
  have h3 : P[v2.pc]? = some (.word (.add 7 6 5)) := by
    rw [p2, p1, p0, pc];exact hp 3 (by simp [prepare])
  obtain ⟨v3,r3,p3,m3,f3⟩ := add (x := v2) C h3
  rw [f2 5 (by decide)] at m3
  have a3 : (v3.mem 7).toNat = 3 := by
    rw [m3,MachineLemmas.toNat_add_of_lt _ _ (by rw [a1, a2];omega),a1, a2]
  have h4 : P[v3.pc]? = some (.word (.add 8 6 6)) := by
    rw [p3, p2, p1, p0, pc];exact hp 4 (by simp [prepare])
  obtain ⟨v4,r4,p4,m4,f4⟩ := add (x := v3) C h4
  rw [f3 6 (by decide)] at m4
  have a4 : (v4.mem 8).toNat = 4 := by
    rw [m4,MachineLemmas.toNat_add_of_lt _ _ (by rw [a2];omega),a2]
  have h5 : P[v4.pc]? = some (.word (.add 11 34 27)) := by
    rw [p4, p3, p2, p1, p0, pc];exact hp 5 (by simp [prepare])
  obtain ⟨v5,r5,p5,m5,f5⟩ := add (x := v4) C h5
  rw [f4 27 (by decide), f3 27 (by decide), f2 27 (by decide), f1 27 (by decide), f0 27 (by decide)] at m5
  rw [f4 34 (by decide), f3 34 (by decide), f2 34 (by decide), f1 34 (by decide), f0 34 (by decide)] at m5
  have a5 : (v5.mem 11).toNat = pat.length := by
    simp [m5,zero,lcp,hit]
  have h6 : P[v5.pc]? = some (.word (.load 12 18)) := by
    rw [p5, p4, p3, p2, p1, p0, pc];exact hp 6 (by simp [prepare])
  obtain ⟨v6,r6,p6,m6,f6⟩ := load (x := v5) C h6
  rw [f5 18 (by decide), f4 18 (by decide), f3 18 (by decide), f2 18 (by decide), f1 18 (by decide), f0 18 (by decide)] at m6
  have a6 : (v6.mem 12).toNat = db.length := by
    rw [m6,ha, f5 (addr) (by omega), f4 (addr) (by omega), f3 (addr) (by omega), f2 (addr) (by omega), f1 (addr) (by omega), f0 (addr) (by omega),size]
  have h7 : P[v6.pc]? = some (.word (.add 12 19 12)) := by
    rw [p6, p5, p4, p3, p2, p1, p0, pc];exact hp 7 (by simp [prepare])
  obtain ⟨v7,r7,p7,m7,f7⟩ := add (x := v6) C h7
  rw [f6 19 (by decide), f5 19 (by decide), f4 19 (by decide), f3 19 (by decide), f2 19 (by decide), f1 19 (by decide), f0 19 (by decide)] at m7
  have a7 : (v7.mem 12).toNat = off+db.length := by
    rw [m7,MachineLemmas.toNat_add_of_lt _ _ (by rw [a6, ho];omega),a6, ho]
  have h8 : P[v7.pc]? = some (.word (.add 1 18 26)) := by
    rw [p7, p6, p5, p4, p3, p2, p1, p0, pc];exact hp 8 (by simp [prepare])
  obtain ⟨v8,r8,p8,m8,f8⟩ := add (x := v7) C h8
  rw [f7 18 (by decide), f6 18 (by decide), f5 18 (by decide), f4 18 (by decide), f3 18 (by decide), f2 18 (by decide), f1 18 (by decide), f0 18 (by decide)] at m8
  rw [f7 26 (by decide), f6 26 (by decide), f5 26 (by decide), f4 26 (by decide), f3 26 (by decide), f2 26 (by decide), f1 26 (by decide), f0 26 (by decide)] at m8
  have a8 : (v8.mem 1).toNat = addr+1 := by
    rw [m8,MachineLemmas.toNat_add_of_lt _ _ (by rw [ha, one];omega),ha, one]
  have h9 : P[v8.pc]? = some (.word (.load 1 1)) := by
    rw [p8, p7, p6, p5, p4, p3, p2, p1, p0, pc];exact hp 9 (by simp [prepare])
  obtain ⟨v9,r9,p9,m9,f9⟩ := load (x := v8) C h9
  have a9 : (v9.mem 1).toNat = ptr := by
    rw [m9,a8, f8 (addr+1) (by omega), f7 (addr+1) (by omega), f6 (addr+1) (by omega), f5 (addr+1) (by omega), f4 (addr+1) (by omega), f3 (addr+1) (by omega), f2 (addr+1) (by omega), f1 (addr+1) (by omega), f0 (addr+1) (by omega),pointer]
  refine ⟨_,(((((((((r0.emptyLeft r1).emptyLeft r2).emptyLeft r3).emptyLeft r4).emptyLeft r5).emptyLeft r6).emptyLeft r7).emptyLeft r8).emptyLeft r9),by rw [p9, p8, p7, p6, p5, p4, p3, p2, p1, p0, pc],⟨?_,?_,fun _ _ => rfl⟩,a9,?_,?_,?_⟩
  · rw [f9 2 (by decide), f8 2 (by decide), f7 2 (by decide), f6 2 (by decide), f5 2 (by decide), f4 2 (by decide), f3 2 (by decide), f2 2 (by decide), f1 2 (by decide), a0]
  · intro d hd hd2
    interval_cases d
    · rw [f9 5 (by decide), f8 5 (by decide), f7 5 (by decide), f6 5 (by decide), f5 5 (by decide), f4 5 (by decide), f3 5 (by decide), f2 5 (by decide), a1]
    · rw [f9 6 (by decide), f8 6 (by decide), f7 6 (by decide), f6 6 (by decide), f5 6 (by decide), f4 6 (by decide), f3 6 (by decide), a2]
    · rw [f9 7 (by decide), f8 7 (by decide), f7 7 (by decide), f6 7 (by decide), f5 7 (by decide), f4 7 (by decide), a3]
    · rw [f9 8 (by decide), f8 8 (by decide), f7 8 (by decide), f6 8 (by decide), f5 8 (by decide), a4]
  · rw [f9 11 (by decide), f8 11 (by decide), f7 11 (by decide), f6 11 (by decide), a5]
  · rw [f9 12 (by decide), f8 12 (by decide), a7]
  · intro z hz
    simp [kept] at hz
    rw [f9 z (by omega), f8 z (by omega), f7 z (by omega), f6 z (by omega), f5 z (by omega), f4 z (by omega), f3 z (by omega), f2 z (by omega), f1 z (by omega), f0 z (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
def primaryCode (b exit : ℕ) :=
  byClass b (b+6) exit ++ (prepare ++ directCode (b+16) exit)
def DirectImage (db : List Entry) (addr ptr off : ℕ) (x : Config w) :=
  (x.mem 18).toNat = addr ∧ 128 ≤ addr ∧ addr+1 < 2^w ∧
  (x.mem 19).toNat = off ∧ off+db.length < 2^(w-1) ∧
  (x.mem addr).toNat = db.length ∧ (x.mem (addr+1)).toNat = ptr ∧
  128 ≤ ptr ∧ ptr+(10*db.length+5) ≤ 2^w ∧
  Tape x.mem ptr (tapeOf w ptr off (weights (groups db)))
theorem DirectImage.frame {db : List Entry} {addr ptr off : ℕ} {rs : List ℕ}
    (h : DirectImage db addr ptr off x) (f : Protected rs x y) (h18 : 18 ∈ rs) (h19 : 19 ∈ rs) :
    DirectImage db addr ptr off y := by
  obtain ⟨a,l,t,o,s,c,p,b,m,r⟩ := h
  refine ⟨?_,l,t,?_,s,?_,?_,b,m,?_⟩
  · rw [f 18 (Or.inl h18),a]
  · rw [f 19 (Or.inl h19),o]
  · rw [f _ (by right;omega),c]
  · rw [f _ (by right;omega),p]
  · intro j hj;rw [f _ (by right;omega)];exact r j hj
theorem primary_read (C : Corpus) {addr ptr off : ℕ} {db : List Entry} {pat : Word}
    (hp : s4b_AtO P b (primaryCode b exit)) (pc : x.pc = b)
    (hs : Stack x i j p) (cls : Classified db pat x) (h : DirectImage db addr ptr off x)
    (href : (ref db).length < 2^(w-1)) (hlen : pat.length < 2^(w-1)) :
    ∃ y, Runs P C x y (9*depth db.length+38)
      (encode (shiftBy off (primary db pat))) ∧ y.pc = exit ∧ Protected kept x y := by
  rw [primaryCode] at hp
  obtain ⟨u,hu,pu,fu⟩ := byClass_run C (at_left hp) pc hs cls
  have keptU : Protected kept x u := by intro z hz;simp [kept] at hz;exact fu z (by omega)
  by_cases ended : cut db pat = pat.length
  · rw [if_pos ended] at pu
    have rest : s4b_AtO P (b+6) (prepare ++ directCode (b+16) exit) := at_right hp
    have clsU : Classified db pat u := by
      unfold Classified;rw [fu _ (by decide),fu _ (by decide)];exact cls
    obtain ⟨ha,lo,fit,ho,bound,size,pointer,root,cap,tape⟩ :=
      h.frame keptU (by simp [kept]) (by simp [kept])
    obtain ⟨v,hv,pv,ready,hptr,h11,h12,fv⟩ := prepare_run C (at_left rest) pu
      (keptU.stack hs) clsU ended ha lo fit ho bound size pointer
    have image := h.frame (keptU.join fv) (by simp [kept]) (by simp [kept])
    have tapeV : Tape v.mem ptr (tapeOf w ptr off (weights (groups db))) :=
      image.2.2.2.2.2.2.2.2.2
    have direct : s4b_AtO P (b+16) (directCode (b+16) exit) := at_right rest
    obtain ⟨y,hy,py⟩ := direct_run C direct db pat off hs.1.2.2.2 root cap bound hlen href
      pv ready hptr h11 h12 tapeV
    refine ⟨y,((hu.emptyLeft hv).emptyLeft
      (hy.weaken (fun _ h => False.elim h) le_rfl)).weaken (by omega),py,?_⟩
    apply (keptU.join fv).join
    intro z hz;apply hy.last.2;simp [kept] at hz;unfold protectedCell;omega
  · rw [if_neg ended] at pu
    rw [primary,if_neg ended]
    exact ⟨u,hu.weaken (by omega),pu,keptU⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- DispatchSelect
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
def classifyTable (deep flat : ℕ) :=
  [.sub 30 18 26,.load 30 30] ++ test 27 30 deep flat
def Tagged (addr flag : ℕ) (x : Config w) :=
  (x.mem 18).toNat = addr ∧ 129 ≤ addr ∧ (x.mem (addr-1)).toNat = flag ∧ flag < 2^(w-1)
theorem classify_run (C : Corpus) {addr flag : ℕ} (hp : s4b_AtO P b (classifyTable yes no))
    (pc : x.pc = b) (hs : Stack x i j p) (header : Tagged addr flag x) :
    ∃ y, Runs P C x y 5 [] ∧ y.pc = (if 0 < flag then yes else no) ∧
      (y.mem 30).toNat = flag ∧ Protected kept x y := by
  obtain ⟨ha,lo,size,fit⟩ := header
  obtain ⟨u,hu,pu,mu,fu⟩ := sub (x := x) (P := P) (r := 30) (i := 18) (j := 26) C
    (by rw [pc];exact hp 0 (by simp [classifyTable]))
  have a : (u.mem 30).toNat = addr-1 := by
    rw [mu,MachineLemmas.toNat_sub_of_le _ _ (by rw [ha,hs.one];omega),ha,hs.one]
  obtain ⟨v,hv,pv,mv,fv⟩ := load (x := u) (P := P) (r := 30) (i := 30) C
    (by rw [pu,pc];exact hp 1 (by simp [classifyTable]))
  have fl : (v.mem 30).toNat = flag := by rw [mv,a,fu _ (by omega),size]
  have ze : (v.mem 27).toNat = 0 := by rw [fv _ (by decide),fu _ (by decide),hs.zero];rfl
  obtain ⟨y,hy,py,fy⟩ := test_run C (at_right (u := [.sub 30 18 26,.load 30 30])
    (v := test 27 30 yes no) hp) (x := v) (by rw [pv,pu,pc];rfl) hs.1.2.2.2
    (by omega) (by omega)
  rw [fl,ze] at py
  refine ⟨y,(hu.emptyLeft hv).emptyLeft hy,py,by rw [fy _ (by decide),fl],?_⟩
  intro z hz;simp [kept] at hz
  rw [fy z (by omega),fv z (by omega),fu z (by omega)]
def internalBudget (n d h : ℕ) := 96*(d+h)+9*depth n+124
theorem start_internal {addr ptr k : ℕ} {tabs : Tables} {edit : Bool} {db : List Entry}
    {D E : Desc} (nonempty : db ≠ []) (hw : Leaf.Small w C)
    (start : s4b_AtO P b cmpSetup) (hp : placed P (b+2) (Leaf.cmpCode (b+2) yes))
    (direct : s4b_AtO P yes (primaryCode yes exit))
    (pc : x.pc = b) (hs : Stack x i j p)
    (queryTape : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 17) D)
    (refTape : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 30) E)
    (href : Leaf.spell C E = ref db)
    (hl : (Leaf.spell C D).length < 2^(w-1)) (hr : (ref db).length < 2^(w-1))
    (image : DirectImage db addr ptr (locate (terminal (groups db)) tabs) x) :
    ∃ y, Runs P C x y (internalBudget db.length D.length E.length)
      (localWords tabs edit (k+1,Leaf.spell C D,db)) ∧ y.pc = exit ∧ Protected kept x y := by
  obtain ⟨u,hu,pu,cls,fu⟩ := classified_run hw start hp pc hs.zero queryTape refTape href
    (hl.trans_le hw.size.2)
  have f : Protected kept x u := by intro z hz;apply fu;simp [kept] at hz ⊢;omega
  obtain ⟨y,hy,py,fy⟩ := primary_read C direct pu (f.stack hs) cls
    (image.frame f (by simp [kept]) (by simp [kept])) hr hl
  simp only [localWords,wire,first,if_neg nonempty,emit,initial,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  exact ⟨y,(hu.emptyLeft hy).weaken (by unfold internalBudget;omega),py,f.join fy⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
structure StartCode (P : OracleProgram) (a : Ports) (flat writer deep emitPC : ℕ) : Prop where
  tag : s4b_AtO P a.enter (classifyTable deep flat)
  exact : placed P flat (Leaf.leafCode flat writer)
  write : s4b_AtO P writer (leafWrite writer a.resume)
  init : s4b_AtO P deep cmpSetup
  compare : placed P (deep+2) (Leaf.cmpCode (deep+2) emitPC)
  direct : s4b_AtO P emitPC (primaryCode emitPC a.resume)
def EntryImage (w : ℕ) (C : Corpus) (tabs : Tables) (limit : ℕ)
    (k : ℕ) (pat : Word) (db : List Entry) (x : Config w) :=
  Leaf.Small w C ∧ pat.length < 2^(w-1) ∧
  ∃ addr D, Leaf.spell C D = pat ∧
    Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 17) D ∧
    (((k = 0 ∨ db = []) ∧ Tagged addr 0 x ∧
      (db ≠ [] → zeroLabD db ∈ tabs) ∧ tabs.flatten.length < 2^(w-1) ∧
      (x.mem 19).toNat = locate (zeroLabD db) tabs ∧
      ∃ T h, Leaf.Vector w C (Leaf.regs x) addr T ∧ rowsOf (wordAt C) T = sortRows db ∧
        Leaf.Short T h ∧ Leaf.leafBudget D.length h T.length + 14 ≤ limit) ∨
    (0 < k ∧ db ≠ [] ∧ ∃ ptr flag E, Tagged addr flag x ∧
      Leaf.Tape w C (Leaf.regs x) flag E ∧ Leaf.spell C E = ref db ∧
      (ref db).length < 2^(w-1) ∧ DirectImage db addr ptr (locate (terminal (groups db)) tabs) x ∧
      internalBudget db.length D.length E.length + 5 ≤ limit))
theorem Protected.regs (f : Protected kept x y) (z : ℕ) (h : 128 ≤ z) :
    Leaf.regs y z = Leaf.regs x z := by unfold Leaf.regs;rw [f z (by right;omega)]
theorem Protected.query {D : Desc} (f : Protected kept x y)
    (t : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 17) D) :
    Leaf.Tape w C (Leaf.regs y) (Leaf.regs y 17) D := by
  rw [show Leaf.regs y 17 = Leaf.regs x 17 by unfold Leaf.regs;rw [f 17 (by simp [kept])]]
  exact t.frame f.regs
theorem entry_run {a : Ports} {flat writer deep emitPC cost k : ℕ} {db : List Entry} {pat : Word}
    {tabs : Tables} (edit : Bool)
    (code : StartCode P a flat writer deep emitPC) (pc : x.pc = a.enter) (stack : Stack x i j p)
    (image : EntryImage w C tabs cost k pat db x) :
    ∃ y, Runs P C x y cost (localWords tabs edit (k,pat,db)) ∧ y.pc = a.resume ∧ Protected kept x y := by
  obtain ⟨hw,len,addr,D,rfl,query,h⟩ := image
  rcases h with h|h
  · obtain ⟨base,header,present,fit,off,T,h,vec,rows,short,budget⟩ := h
    obtain ⟨u,hu,pu,_,fu⟩ := classify_run C code.tag pc stack header
    rw [if_neg (by decide)] at pu
    have tape : Leaf.Input w C (Leaf.regs u) D T := by
      refine ⟨fu.query query,?_⟩
      rw [show Leaf.regs u 18 = addr by unfold Leaf.regs;rw [fu 18 (by simp [kept]),header.1]]
      exact vec.frame fu.regs
    obtain ⟨y,hy,py,fy⟩ := leaf_link C tabs edit D T db hw code.exact pu tape rows short
      (len.trans_le hw.size.2) present fit code.write (fu.stack stack) (by rw [fu _ (by simp [kept]),off])
    have e : localWords tabs edit (k,Leaf.spell C D,db) =
        localWords tabs edit (0,Leaf.spell C D,db) := by
      rcases base with rfl|rfl
      · rfl
      cases k <;> rfl
    rw [e]
    exact ⟨y,(hu.emptyLeft hy).weaken (by omega),py,fu.join fy⟩
  · obtain ⟨pos,ne,ptr,flag,E,header,refTape,hr,small,direct,budget⟩ := h
    obtain ⟨u,hu,pu,flag',fu⟩ := classify_run C code.tag pc stack header
    have := refTape.bounds.1
    rw [if_pos (by omega)] at pu
    have tape : Leaf.Tape w C (Leaf.regs u) (Leaf.regs u 30) E := by
      rw [show Leaf.regs u 30 = flag from flag'];exact refTape.frame fu.regs
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨y,hy,py,fy⟩ := start_internal (k:=k) (edit:=edit) ne hw code.init code.compare code.direct
        pu (fu.stack stack) (fu.query query) tape hr len small
        (direct.frame fu (by simp [kept]) (by simp [kept]))
      exact ⟨y,(hu.emptyLeft hy).weaken (by omega),py,fu.join fy⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def mode (db : List Entry) (pat : Word) : ℕ :=
  if cut db pat = pat.length then 2 else if cut db pat < (ref db).length then 3 else 4
def routeKey (db : List Entry) (pat : Word) (selector : ℕ) :=
  if selector = 4 then (pat.drop (cut db pat)).headD 0 + 1 else cut db pat
theorem which_mode (db : List Entry) (pat : Word) :
    mode db pat = 2 ∨ mode db pat = 3 ∨ mode db pat = 4 := by
  unfold mode;split
  · exact Or.inl rfl
  split <;> simp
theorem vector_eq (edit : Bool) (k : ℕ) (db : List Entry) (pat : Word)
    (ne : db ≠ []) :
    directory edit k db (mode db pat) (route (routeKey db pat (mode db pat))
      (selectTree db (mode db pat))) = menu edit k db pat := by
  have left := cut_left db pat
  by_cases hp : cut db pat = pat.length
  · simp [mode,hp,menu,ne,directory,selectTree,routeKey,routeBuckets,outerMenu,outer]
    rfl
  by_cases hr : cut db pat < (ref db).length
  · simp [mode,hp,hr,hr.ne,menu,ne,directory,selectTree,routeKey,routeBuckets]
    rfl
  · have e : cut db pat = (ref db).length := by omega
    have diff : (ref db).length ≠ pat.length := by omega
    have hm : mode db pat = 4 := by simp [mode,hp,hr]
    simp [hm,diff,menu,ne,directory,selectTree,routeKey,routeBuckets,innerDirectory,
      outer,outerMenu,e]
    rfl
theorem vector_steps (db : List Entry) (m q : ℕ) :
    (route q (selectTree db m)).steps ≤ depth db.length := by
  by_cases h : m = 4
  · have := (bucket_partition_local NextLetter.tag (terminalRows db) q).2.2.2.1
    rw [selectTree,routeBuckets,if_pos h]
    exact this.trans (Nat.succ_le_succ (Nat.log_mono_right (terminalRows_le db)))
  rw [selectTree,routeBuckets,if_neg h]
  exact (bucket_partition_local (off db) db q).2.2.2.1
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def initMode : List Instr :=
  [.add 28 26 26, .add 29 34 27, .add 4 28 28, .add 4 4 26, .add 4 18 4, .load 4 4]
theorem initMode_run (C : Corpus) {addr len d : ℕ}
    (hp : s4b_AtO P b initMode) (pc : x.pc = b) (hs : Stack x i j p)
    (ha : (x.mem 18).toNat = addr) (lo : 128 ≤ addr) (fit : addr+5 < 2^w)
    (hd : (x.mem 34).toNat = d) (length : (x.mem (addr+5)).toNat = len) :
    ∃ y, Runs P C x y 6 [] ∧ y.pc = b+6 ∧ (y.mem 28).toNat = 2 ∧
      (y.mem 29).toNat = d ∧ (y.mem 4).toNat = len ∧ Protected (30::31::34::35::kept) x y := by
  have one := hs.one
  have zero := hs.zero
  have h0 : P[x.pc]? = some (.word (.add 28 26 26)) := by
    rw [pc];exact hp 0 (by simp [initMode])
  obtain ⟨v0,r0,p0,m0,f0⟩ := add (x := x) C h0
  have a0 : (v0.mem 28).toNat = 2 := by
    rw [m0,MachineLemmas.toNat_add_of_lt _ _ (by rw [one];omega),one]
  have h1 : P[v0.pc]? = some (.word (.add 29 34 27)) := by
    rw [p0, pc];exact hp 1 (by simp [initMode])
  obtain ⟨v1,r1,p1,m1,f1⟩ := add (x := v0) C h1
  rw [f0 27 (by decide)] at m1
  rw [f0 34 (by decide)] at m1
  have a1 : (v1.mem 29).toNat = d := by
    simp [m1,zero,hd]
  have h2 : P[v1.pc]? = some (.word (.add 4 28 28)) := by
    rw [p1, p0, pc];exact hp 2 (by simp [initMode])
  obtain ⟨v2,r2,p2,m2,f2⟩ := add (x := v1) C h2
  rw [f1 28 (by decide)] at m2
  have a2 : (v2.mem 4).toNat = 4 := by
    rw [m2,MachineLemmas.toNat_add_of_lt _ _ (by rw [a0];omega),a0]
  have h3 : P[v2.pc]? = some (.word (.add 4 4 26)) := by
    rw [p2, p1, p0, pc];exact hp 3 (by simp [initMode])
  obtain ⟨v3,r3,p3,m3,f3⟩ := add (x := v2) C h3
  rw [f2 26 (by decide), f1 26 (by decide), f0 26 (by decide)] at m3
  have a3 : (v3.mem 4).toNat = 5 := by
    rw [m3,MachineLemmas.toNat_add_of_lt _ _ (by rw [a2,one];omega),a2,one]
  have h4 : P[v3.pc]? = some (.word (.add 4 18 4)) := by
    rw [p3, p2, p1, p0, pc];exact hp 4 (by simp [initMode])
  obtain ⟨v4,r4,p4,m4,f4⟩ := add (x := v3) C h4
  rw [f3 18 (by decide), f2 18 (by decide), f1 18 (by decide), f0 18 (by decide)] at m4
  have a4 : (v4.mem 4).toNat = addr+5 := by
    rw [m4,MachineLemmas.toNat_add_of_lt _ _ (by rw [ha,a3];omega),ha,a3]
  have h5 : P[v4.pc]? = some (.word (.load 4 4)) := by
    rw [p4, p3, p2, p1, p0, pc];exact hp 5 (by simp [initMode])
  obtain ⟨v5,r5,p5,m5,f5⟩ := load (x := v4) C h5
  have a5 : (v5.mem 4).toNat = len := by
    rw [m5,a4,f4 (addr+5) (by omega), f3 (addr+5) (by omega), f2 (addr+5) (by omega), f1 (addr+5) (by omega), f0 (addr+5) (by omega),length]
  refine ⟨_,(((((r0.emptyLeft r1).emptyLeft r2).emptyLeft r3).emptyLeft r4).emptyLeft r5),by rw [p5, p4, p3, p2, p1, p0, pc],?_,?_,a5,?_⟩
  · rw [f5 28 (by decide), f4 28 (by decide), f3 28 (by decide), f2 28 (by decide), f1 28 (by decide), a0]
  · rw [f5 29 (by decide), f4 29 (by decide), f3 29 (by decide), f2 29 (by decide), a1]
  · intro z hz
    simp [kept] at hz
    rw [f5 z (by omega), f4 z (by omega), f3 z (by omega), f2 z (by omega), f1 z (by omega), f0 z (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def branchMode (b next probe : ℕ) :=
  initMode ++ (byClass (b+6) next (b+12) ++
    [Instr.add 28 28 26] ++ test 34 4 next probe)
def finishMode (next : ℕ) : List Instr :=
  [.add 28 28 26,.add 29 38 26,.jmp next]
def preserved := 30::31::34::kept
theorem Same.hold (f : Same x y) : Protected preserved x y := by
  intro z hz;apply f;simp [preserved,kept] at hz;omega
theorem Protected.reduce {rs : List ℕ} (h : Protected rs x y) (g : preserved ⊆ rs) :
    Protected preserved x y := by
  intro z hz;exact h z (hz.imp_left (fun a => g a))
theorem Protected.retain (h : Protected preserved x y) : Protected kept x y := by
  intro z hz;apply h;simp [kept,preserved] at hz ⊢;omega
theorem incMode (C : Corpus) (hp : P[x.pc]? = some (.word (.add 28 28 26)))
    (hi : (x.mem 28).toNat = d) (hs : Stack x i j p) (hd : d ≤ 3) :
    ∃ y, Runs P C x y 1 [] ∧ y.pc = x.pc+1 ∧ (y.mem 28).toNat = d+1 ∧
      ∀ z, z ≠ 28 → y.mem z = x.mem z := by
  obtain ⟨y,hy,py,my,fy⟩ := add (x := x) C hp
  have := hs.lo
  have := hs.2.2.1
  have := hs.fit
  exact ⟨y,hy,py,by
    rw [my,MachineLemmas.toNat_add_of_lt _ _ (by rw [hi,hs.one];omega),hi,hs.one],fy⟩
theorem finishMode_run (C : Corpus) {a : ℕ} (hp : s4b_AtO P b (finishMode exit)) (pc : x.pc = b)
    (hi : (x.mem 28).toNat = 3) (hs : Stack x i j p)
    (ha : (x.mem 38).toNat = a) (small : a+1 < 2^(w-1)) :
    ∃ y, Runs P C x y 3 [] ∧ y.pc = exit ∧ (y.mem 28).toNat = 4 ∧
      (y.mem 29).toNat = a+1 ∧ Protected preserved x y := by
  obtain ⟨u,hu,pu,mu,fu⟩ := incMode (P := P) C
    (by rw [pc];exact hp 0 (by simp [finishMode])) hi hs le_rfl
  obtain ⟨v,hv,pv,mv,fv⟩ := add (P := P) (x := u) (r := 29) (i := 38) (j := 26) C
    (by rw [pu,pc];exact hp 1 (by simp [finishMode]))
  have go := jmp (x := v) (P := P) (q := exit) C
    (by rw [pv,pu,pc];exact hp 2 (by simp [finishMode]))
  have := s4b_pow_half hs.1.2.2.2
  refine ⟨_,(hu.emptyLeft hv).emptyLeft go,rfl,?_,?_,?_⟩
  · change (v.mem 28).toNat = _
    rw [fv 28 (by decide),mu]
  · change (v.mem 29).toNat = _
    rw [mv,fu 38 (by decide),fu 26 (by decide),MachineLemmas.toNat_add_of_lt _ _
      (by rw [ha,hs.one];omega),ha,hs.one]
  · intro z hz;simp [preserved,kept] at hz
    change v.mem z = _
    rw [fv _ (by omega),fu _ (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def ModeReady (db : List Entry) (pat : Word) (y : Config w) :=
  (y.mem 28).toNat = mode db pat ∧ (y.mem 29).toNat = routeKey db pat (mode db pat)
set_option maxHeartbeats 700000 in
theorem branchMode_run {db : List Entry} {D : Desc} {probe tail addr : ℕ}
    (hw : Leaf.Small w C) (hp : s4b_AtO P b (branchMode b exit probe))
    (hprobe : placed P probe (Leaf.Edit.probeCode probe tail))
    (htail : s4b_AtO P tail (finishMode exit))
    (pc : x.pc = b) (hs : Stack x i j p)
    (ha : (x.mem 18).toNat = addr) (lo : 128 ≤ addr) (fit : addr+5 < 2^w)
    (length : (x.mem (addr+5)).toNat = (ref db).length)
    (hr : (ref db).length < 2^(w-1))
    (cls : Classified db (Leaf.spell C D) x)
    (query : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 17) D)
    (letter : routeKey db (Leaf.spell C D) (mode db (Leaf.spell C D)) < 2^(w-1)) :
    ∃ y, Runs P C x y (30*D.length+45) [] ∧ y.pc = exit ∧
      ModeReady db (Leaf.spell C D) y ∧ Protected preserved x y := by
  rw [branchMode] at hp
  obtain ⟨u,hu,pu,mu,qu,lu,fu⟩ := initMode_run C (at_left hp) pc hs ha lo fit cls.1 length
  have gu := fu.reduce (by intro z hz;simp [preserved] at hz ⊢;tauto)
  have clsU : Classified db (Leaf.spell C D) u := by
    unfold Classified;rw [fu _ (by simp),fu _ (by simp)];exact cls
  have r := at_right hp
  obtain ⟨v,hv,pv,fv⟩ := byClass_run C (at_left (at_left r)) pu (fu.stack hs) clsU
  have hv' := hu.emptyLeft hv
  have gv := gu.join fv.hold
  have mv : (v.mem 28).toNat = 2 := by rw [fv _ (by decide),mu]
  have qv : (v.mem 29).toNat = cut db (Leaf.spell C D) := by rw [fv _ (by decide),qu]
  split at pv
  · rename_i endP
    exact ⟨v,hv'.weaken (by omega),pv,by simp [ModeReady,mode,endP,routeKey,mv,qv],gv⟩
  rename_i notEnd
  have ic : P[v.pc]? = some (.word (.add 28 28 26)) := by
    rw [pv];exact at_right (at_left r) 0 (by simp)
  obtain ⟨z,hz,pz,mz,fz⟩ := incMode C ic mv (gv.stack hs) (by decide)
  have gz : Protected preserved x z := by
    apply gv.join;intro z hz';apply fz;simp [preserved,kept] at hz';omega
  have h34 : (z.mem 34).toNat = cut db (Leaf.spell C D) := by
    rw [gz 34 (by simp [preserved]),cls.1]
  have h4 : (z.mem 4).toNat = (ref db).length := by rw [fz _ (by decide),fv _ (by decide),lu]
  have dsmall := (cut_left db (Leaf.spell C D)).trans_lt hr
  obtain ⟨t,ht,pt,ft⟩ := test_run C (at_right r) (x := z)
    (by rw [pz,pv];rfl) hs.1.2.2.2 (by rw [h34];exact dsmall) (by rw [h4];exact hr)
  have gt := gz.join ft.hold
  have ht' := (hv'.emptyLeft hz).emptyLeft ht
  rw [h34,h4] at pt
  have mt : (t.mem 28).toNat = 3 := by rw [ft _ (by decide),mz]
  split at pt
  · rename_i notRef
    have qt : (t.mem 29).toNat = cut db (Leaf.spell C D) := by
      rw [ft _ (by decide),fz _ (by decide),qv]
    exact ⟨t,ht'.weaken (by omega),pt,by simp [ModeReady,mode,notEnd,notRef,mt,qt,routeKey],gt⟩
  rename_i atRef
  have d : Leaf.regs t 34 = cut db (Leaf.spell C D) := by
    unfold Leaf.regs;rw [ft _ (by decide),h34]
  obtain ⟨l,hl,pl,fl,ll,_⟩ := Leaf.Edit.probe_run hw hprobe pt (gt.retain.query query)
    (d.trans_lt dsmall)
  have gl : Protected preserved x l := by
    apply gt.join;intro z hz';apply fl;simp [preserved,kept] at hz';omega
  have hl' : Runs P C t l (30*D.length+26) [] := hl.weaken (fun _ h => h.elim) le_rfl
  rw [d] at ll
  have e : mode db (Leaf.spell C D) = 4 := by simp [mode,notEnd,atRef]
  simp only [e,routeKey,if_pos rfl] at letter
  obtain ⟨y,hy,py,my,qy,fy⟩ := finishMode_run C htail pl
    (by rw [fl _ (by omega),mt]) (gl.stack hs) ll letter
  exact ⟨y,((ht'.emptyLeft hl').emptyLeft hy).weaken (by omega),py,
    by rw [ModeReady,e];exact ⟨my,qy⟩,gl.join fy⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def setupPick : List Instr :=
  [.add 2 29 27, .add 5 26 27, .add 6 5 5, .add 7 6 5, .add 8 6 6, .add 14 21 27, .add 33 30 27, .add 1 18 28, .load 1 1]
theorem setupPick_run (C : Corpus) {addr ptr key sel idx flag : ℕ}
    (hp : s4b_AtO P b setupPick) (pc : x.pc = b) (hs : Stack x i j p)
    (ha : (x.mem 18).toNat = addr) (lo : 128 ≤ addr) (fit : addr+sel < 2^w)
    (hi : (x.mem 21).toNat = idx) (hf : (x.mem 30).toNat = flag)
    (hm : (x.mem 28).toNat = sel) (hq : (x.mem 29).toNat = key)
    (pointer : (x.mem (addr+sel)).toNat = ptr) :
    ∃ y, Runs P C x y 9 [] ∧ y.pc = b+9 ∧ Ready y.mem key y ∧
      (y.mem 1).toNat = ptr ∧ (y.mem 14).toNat = idx ∧
      (y.mem 33).toNat = flag ∧ Protected (31::34::kept) x y := by
  have one := hs.one
  have zero := hs.zero
  have h0 : P[x.pc]? = some (.word (.add 2 29 27)) := by
    rw [pc];exact hp 0 (by simp [setupPick])
  obtain ⟨v0,r0,p0,m0,f0⟩ := add (x := x) C h0
  have a0 : (v0.mem 2).toNat = key := by
    simp [m0,zero,hq]
  have h1 : P[v0.pc]? = some (.word (.add 5 26 27)) := by
    rw [p0, pc];exact hp 1 (by simp [setupPick])
  obtain ⟨v1,r1,p1,m1,f1⟩ := add (x := v0) C h1
  rw [f0 26 (by decide)] at m1
  rw [f0 27 (by decide)] at m1
  have a1 : (v1.mem 5).toNat = 1 := by
    simp [m1,zero,one]
  have h2 : P[v1.pc]? = some (.word (.add 6 5 5)) := by
    rw [p1, p0, pc];exact hp 2 (by simp [setupPick])
  obtain ⟨v2,r2,p2,m2,f2⟩ := add (x := v1) C h2
  have a2 : (v2.mem 6).toNat = 2 := by
    rw [m2,MachineLemmas.toNat_add_of_lt _ _ (by rw [a1];omega),a1]
  have h3 : P[v2.pc]? = some (.word (.add 7 6 5)) := by
    rw [p2, p1, p0, pc];exact hp 3 (by simp [setupPick])
  obtain ⟨v3,r3,p3,m3,f3⟩ := add (x := v2) C h3
  rw [f2 5 (by decide)] at m3
  have a3 : (v3.mem 7).toNat = 3 := by
    rw [m3,MachineLemmas.toNat_add_of_lt _ _ (by rw [a1,a2];omega),a1,a2]
  have h4 : P[v3.pc]? = some (.word (.add 8 6 6)) := by
    rw [p3, p2, p1, p0, pc];exact hp 4 (by simp [setupPick])
  obtain ⟨v4,r4,p4,m4,f4⟩ := add (x := v3) C h4
  rw [f3 6 (by decide)] at m4
  have a4 : (v4.mem 8).toNat = 4 := by
    rw [m4,MachineLemmas.toNat_add_of_lt _ _ (by rw [a2];omega),a2]
  have h5 : P[v4.pc]? = some (.word (.add 14 21 27)) := by
    rw [p4, p3, p2, p1, p0, pc];exact hp 5 (by simp [setupPick])
  obtain ⟨v5,r5,p5,m5,f5⟩ := add (x := v4) C h5
  rw [f4 21 (by decide), f3 21 (by decide), f2 21 (by decide), f1 21 (by decide), f0 21 (by decide)] at m5
  rw [f4 27 (by decide), f3 27 (by decide), f2 27 (by decide), f1 27 (by decide), f0 27 (by decide)] at m5
  have a5 : (v5.mem 14).toNat = idx := by
    simp [m5,zero,hi]
  have h6 : P[v5.pc]? = some (.word (.add 33 30 27)) := by
    rw [p5, p4, p3, p2, p1, p0, pc];exact hp 6 (by simp [setupPick])
  obtain ⟨v6,r6,p6,m6,f6⟩ := add (x := v5) C h6
  rw [f5 27 (by decide), f4 27 (by decide), f3 27 (by decide), f2 27 (by decide), f1 27 (by decide), f0 27 (by decide)] at m6
  rw [f5 30 (by decide), f4 30 (by decide), f3 30 (by decide), f2 30 (by decide), f1 30 (by decide), f0 30 (by decide)] at m6
  have a6 : (v6.mem 33).toNat = flag := by
    simp [m6,zero,hf]
  have h7 : P[v6.pc]? = some (.word (.add 1 18 28)) := by
    rw [p6, p5, p4, p3, p2, p1, p0, pc];exact hp 7 (by simp [setupPick])
  obtain ⟨v7,r7,p7,m7,f7⟩ := add (x := v6) C h7
  rw [f6 18 (by decide), f5 18 (by decide), f4 18 (by decide), f3 18 (by decide), f2 18 (by decide), f1 18 (by decide), f0 18 (by decide)] at m7
  rw [f6 28 (by decide), f5 28 (by decide), f4 28 (by decide), f3 28 (by decide), f2 28 (by decide), f1 28 (by decide), f0 28 (by decide)] at m7
  have a7 : (v7.mem 1).toNat = addr+sel := by
    rw [m7,MachineLemmas.toNat_add_of_lt _ _ (by rw [ha,hm];omega),ha,hm]
  have h8 : P[v7.pc]? = some (.word (.load 1 1)) := by
    rw [p7, p6, p5, p4, p3, p2, p1, p0, pc];exact hp 8 (by simp [setupPick])
  obtain ⟨v8,r8,p8,m8,f8⟩ := load (x := v7) C h8
  have a8 : (v8.mem 1).toNat = ptr := by
    rw [m8,a7,f7 (addr+sel) (by omega), f6 (addr+sel) (by omega), f5 (addr+sel) (by omega), f4 (addr+sel) (by omega), f3 (addr+sel) (by omega), f2 (addr+sel) (by omega), f1 (addr+sel) (by omega), f0 (addr+sel) (by omega),pointer]
  refine ⟨_,((((((((r0.emptyLeft r1).emptyLeft r2).emptyLeft r3).emptyLeft r4).emptyLeft r5).emptyLeft r6).emptyLeft r7).emptyLeft r8),by rw [p8, p7, p6, p5, p4, p3, p2, p1, p0, pc],⟨?_,?_,fun _ _ => rfl⟩,a8,?_,?_,?_⟩
  · rw [f8 2 (by decide), f7 2 (by decide), f6 2 (by decide), f5 2 (by decide), f4 2 (by decide), f3 2 (by decide), f2 2 (by decide), f1 2 (by decide), a0]
  · intro d hd hd2
    interval_cases d
    · rw [f8 5 (by decide), f7 5 (by decide), f6 5 (by decide), f5 5 (by decide), f4 5 (by decide), f3 5 (by decide), f2 5 (by decide), a1]
    · rw [f8 6 (by decide), f7 6 (by decide), f6 6 (by decide), f5 6 (by decide), f4 6 (by decide), f3 6 (by decide), a2]
    · rw [f8 7 (by decide), f7 7 (by decide), f6 7 (by decide), f5 7 (by decide), f4 7 (by decide), a3]
    · rw [f8 8 (by decide), f7 8 (by decide), f6 8 (by decide), f5 8 (by decide), a4]
  · rw [f8 14 (by decide), f7 14 (by decide), f6 14 (by decide), a5]
  · rw [f8 33 (by decide), f7 33 (by decide), a6]
  · intro z hz
    simp [kept] at hz
    rw [f8 z (by omega), f7 z (by omega), f6 z (by omega), f5 z (by omega), f4 z (by omega), f3 z (by omega), f2 z (by omega), f1 z (by omega), f0 z (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- LeafModes
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
def trim (op d : ℕ) : ℕ :=
  if op = 0 then 0 else if op = 1 ∨ op = 4 then d else d+1
def pre (C : Corpus) (D : Desc) (op d : ℕ) : Desc :=
  if op < 3 then [] else Desc.take (wordAt C) d D
def middle (C : Corpus) (R : Desc) (op d : ℕ) : Desc :=
  if op < 4 then [] else [.lit (valueAt C R d)]
def post (C : Corpus) (D : Desc) (op d : ℕ) : Desc :=
  Desc.drop (wordAt C) (trim op d) D
def transform (C : Corpus) (D R : Desc) (op d : ℕ) :=
  (pre C D op d ++ middle C R op d) ++ post C D op d
theorem wide (hw : Small w C) : 5 < 2^(w-1) ∧ 2^(w-1) ≤ 2^w := by
  have h := hw.1
  exact ⟨lt_of_lt_of_le (by decide : 5 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega)),hw.size.2⟩
theorem begin_edit (hw : Small w C) (hp : m 17 < 2^(w-1)) (hs : m 31 < 2^(w-1))
    (hd : m 34+1 < 2^(w-1)) :
    Trip edits w C 1 10 18 m (fun z =>
      (∀ i, i ≤ 31 ∨ i=33 ∨ i=34 ∨ 128 ≤ i → z i = m i) ∧ Fixed z ∧
      z 35 = m 31 ∧ z 32 = m 17 ∧ z 36 = m 34) := by
  have hb := wide hw
  apply Trip.write (i := 0) (d := 60) (op := (.sub 17 17)) (k := 2) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 1) (d := 61) (op := .one) (k := 3) (v := 1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 2) (d := 62) (op := (.add 61 61)) (k := 4) (v := 2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 3) (d := 63) (op := (.add 62 61)) (k := 5) (v := 3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 4) (d := 64) (op := (.add 63 61)) (k := 6) (v := 4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 5) (d := 65) (op := (.add 64 61)) (k := 7) (v := 5)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 6) (d := 35) (op := (.add 31 60)) (k := 8) (v := m 31)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 7) (d := 36) (op := (.add 34 60)) (k := 9) (v := m 34)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 8) (d := 32) (op := (.add 17 60)) (k := 10) (v := m 17)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 35 by omega,show i ≠ 36 by omega,show i ≠ 60 by omega,show i ≠ 61 by omega,show i ≠ 62 by omega,show i ≠ 63 by omega,show i ≠ 64 by omega,show i ≠ 65 by omega]
  · simp [Fixed,Function.update_apply]
theorem skip_pre (hw : Small w C) (hc : Fixed m) (ho : m 22 ≤ 5) (he : m 22 < 3) :
    Trip edits w C 10 32 3 m (fun z => z = m) := by
  have hb := wide hw
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hc
  apply Trip.branch (i := 9) (r := 22) (s := 63) (yes := 32) (no := 11) (k := 32)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4]) <;> omega
  · simp [Function.update_apply,h3,h4] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop;rfl
theorem copy_pre (hw : Small w C) (hc : Fixed m) (ho : m 22 ≤ 5) (he : 3 ≤ m 22) :
    Trip edits w C 10 11 3 m (fun z => z = m) := by
  have hb := wide hw
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hc
  apply Trip.branch (i := 9) (r := 22) (s := 63) (yes := 32) (no := 11) (k := 11)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4]) <;> omega
  · simp [Function.update_apply,h3,h4] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop;rfl
theorem skip_lit (hw : Small w C) (hc : Fixed m) (ho : m 22 ≤ 5) (he : m 22 < 4) :
    Trip edits w C 32 63 3 m (fun z => z = m) := by
  have hb := wide hw
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hc
  apply Trip.branch (i := 31) (r := 22) (s := 64) (yes := 63) (no := 33) (k := 63)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h3,h4]) <;> omega
  · simp [Function.update_apply,h3,h4] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop;rfl
theorem copy_lit (hw : Small w C) (hc : Fixed m) (ho : m 22 ≤ 5) (he : 4 ≤ m 22)
    (hd : m 34+1 < 2^(w-1)) (hp : m 33 < 2^(w-1)) :
    Trip edits w C 32 35 7 m (fun z => Same m z ∧ z 32 = m 33 ∧ z 36 = m 34) := by
  have hb := wide hw
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hc
  apply Trip.branch (i := 31) (r := 22) (s := 64) (yes := 63) (no := 33) (k := 33)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h4]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h4]) <;> omega
  · simp [Function.update_apply,h0,h4] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 32) (d := 36) (op := (.add 34 60)) (k := 34) (v := m 34)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0,h4] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0,h4] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 33) (d := 32) (op := (.add 33 60)) (k := 35) (v := m 33)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0,h4] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0,h4] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hi;simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega]
  · simp [Function.update_apply]
theorem copy_post (hw : Small w C) (hc : Fixed m) (ho : m 22 ≤ 5)
    (hd : m 34+1 < 2^(w-1)) (hp : m 17 < 2^(w-1)) :
    Trip edits w C 63 71 16 m (fun z => Same m z ∧ z 32 = m 17 ∧ z 36 = trim (m 22) (m 34)) := by
  have hb := wide hw
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hc
  apply Trip.write (i := 62) (d := 32) (op := (.add 17 60)) (k := 64) (v := m 17)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  rcases (show m 22 = 0 ∨ m 22 = 1 ∨ m 22 = 2 ∨ m 22 = 3 ∨ m 22 = 4 ∨ m 22 = 5 by omega) with hx|hx|hx|hx|hx|hx
  · apply Trip.branch (i := 63) (r := 22) (s := 61) (yes := 68) (no := 65) (k := 68)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 67) (d := 36) (op := (.add 60 60)) (k := 71) (v := 0)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro i hi;simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega]
    simp [Function.update_apply,trim,hx]
  · apply Trip.branch (i := 63) (r := 22) (s := 61) (yes := 68) (no := 65) (k := 65)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 64) (r := 22) (s := 62) (yes := 69) (no := 66) (k := 69)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 68) (d := 36) (op := (.add 34 60)) (k := 71) (v := m 34)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro i hi;simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega]
    simp [Function.update_apply,trim,hx]
  · apply Trip.branch (i := 63) (r := 22) (s := 61) (yes := 68) (no := 65) (k := 65)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 64) (r := 22) (s := 62) (yes := 69) (no := 66) (k := 66)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 65) (r := 22) (s := 64) (yes := 70) (no := 67) (k := 70)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 69) (d := 36) (op := (.add 34 61)) (k := 71) (v := m 34+1)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro i hi;simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega]
    simp [Function.update_apply,trim,hx]
  · apply Trip.branch (i := 63) (r := 22) (s := 61) (yes := 68) (no := 65) (k := 65)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 64) (r := 22) (s := 62) (yes := 69) (no := 66) (k := 66)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 65) (r := 22) (s := 64) (yes := 70) (no := 67) (k := 70)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 69) (d := 36) (op := (.add 34 61)) (k := 71) (v := m 34+1)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro i hi;simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega]
    simp [Function.update_apply,trim,hx]
  · apply Trip.branch (i := 63) (r := 22) (s := 61) (yes := 68) (no := 65) (k := 65)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 64) (r := 22) (s := 62) (yes := 69) (no := 66) (k := 66)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 65) (r := 22) (s := 64) (yes := 70) (no := 67) (k := 67)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 66) (r := 22) (s := 65) (yes := 69) (no := 70) (k := 69)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 68) (d := 36) (op := (.add 34 60)) (k := 71) (v := m 34)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro i hi;simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega]
    simp [Function.update_apply,trim,hx]
  · apply Trip.branch (i := 63) (r := 22) (s := 61) (yes := 68) (no := 65) (k := 65)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 64) (r := 22) (s := 62) (yes := 69) (no := 66) (k := 66)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 65) (r := 22) (s := 64) (yes := 70) (no := 67) (k := 67)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.branch (i := 66) (r := 22) (s := 65) (yes := 69) (no := 70) (k := 70)
    · rfl
    · decide
    · decide
    · have := hw.1; omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx]) <;> omega
    · simp [Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split <;> omega
    · decide
    apply Trip.write (i := 69) (d := 36) (op := (.add 34 61)) (k := 71) (v := m 34+1)
    · rfl
    · simp [Protect]
    · simp [Op.safe,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · simp [Op.eval,Function.update_apply,h0,h1,h2,h3,h4,h5,hx] <;> first | omega | split_ifs <;> omega
    · omega
    · decide
    apply Trip.stop
    refine ⟨?_,?_⟩
    · intro i hi;simp [Function.update_apply,show i ≠ 32 by omega,show i ≠ 36 by omega]
    simp [Function.update_apply,trim,hx]
def Boundary (m z : Mem) (p q : ℕ) :=
  ∀ i, (128 ≤ i ∧ (i < p ∨ q < i)) → z i = m i
theorem finished (hw : Small w C) (hc : Fixed m) (hp : 128 ≤ m 35) (hl : m 31 < 2^(w-1)) :
    Trip edits w C 94 0 4 m (fun z => Boundary m z (m 35) (m 35) ∧ z (m 35) = 0 ∧ z 22 = m 31) := by
  have hb := wide hw
  have h0 := hc.1
  apply Trip.put (i := 93) (d := 35) (v := 60) (k := 95) (p := m 35) (q := 0)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 94) (d := 22) (op := (.add 31 60)) (k := 0) (v := m 31)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hi;simp [Function.update_apply,show i ≠ 22 by omega,show i ≠ m 35 by omega]
  simp [Function.update_apply,show m 35 ≠ 22 by omega]
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafSplice
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
variable {R : Desc} {op : ℕ}
theorem edit_size (C : Corpus) (D R : Desc) (op d : ℕ) :
    (transform C D R op d).length ≤ D.length + 2 := by
  unfold transform pre middle post trim
  rw [List.length_append,List.length_append]
  have hd := Desc.size_drop_le (wordAt C) D d
  have hd0 := Desc.size_drop_le (wordAt C) D 0
  have hd1 := Desc.size_drop_le (wordAt C) D (d+1)
  have hg := Desc.size_gap (wordAt C) D d 1
  have hs := Desc.size_split (wordAt C) D d
  split_ifs <;> simp only [List.length_cons,List.length_nil] <;> omega
def action (r p : Word) (d op : ℕ) : Word :=
  let h := p.take d
  let x := (r.drop d).headD 0
  match op with
    | 0 => p
    | 1 => p.drop d
    | 2 => (p.drop d).tail
    | 3 => h ++ (p.drop d).tail
    | 4 => h ++ x::(p.drop d)
    | _ => h ++ x::(p.drop d).tail
theorem spelled (C : Corpus) (D R : Desc) (op d : ℕ) :
    spell C (transform C D R op d) = action (spell C R) (spell C D) d op := by
  have hx : valueAt C R d = ((spell C R).drop d).headD 0 := by
    simp [valueAt,List.headD_eq_head?_getD,List.head?_drop]
  have he : (spell C D).drop (d+1) = ((spell C D).drop d).tail := by
    simp
  have app (U V : Desc) : spell C (U++V) = spell C U ++ spell C V :=
    List.flatMap_append
  have take : spell C (Desc.take (wordAt C) d D) = (spell C D).take d :=
    Desc.word_take _ _ _
  have drop (q : ℕ) : spell C (Desc.drop (wordAt C) q D) = (spell C D).drop q :=
    Desc.word_drop _ _ _
  have lit (x : ℕ) : spell C [.lit x] = [x] := rfl
  have litcons (x : ℕ) (U : Desc) : spell C (.lit x :: U) = x :: spell C U := rfl
  have nil : spell C [] = [] := rfl
  match op with
  | 0 | 1 | 2 | 3 | 4 | _+5 =>
    simp (disch := omega) [transform,action,pre,middle,post,trim,app,take,drop,lit,nil,hx,litcons] <;> split_ifs <;> first | omega | simp [take,lit]
theorem prefix_run (hw : Small w C) (hc : Fixed m) (ho : m 22 = op) (hop : op ≤ 5)
    (h : Readable w C m D d) (hs : Room w m (pre C D op d)) :
    Trip edits w C 10 32 (48*D.length+11) m (fun z => Out w C m z (pre C D op d)) := by
  by_cases he : op < 3
  · rw [pre,if_pos he]
    apply (skip_pre hw hc (by omega) (by omega)).map (by omega)
    intro z hz;subst z;exact Same.empty (fun _ _ => rfl)
  rw [pre,if_neg he] at hs ⊢
  apply (copy_pre hw hc (by omega) (by omega)).bind (t := 48*D.length+8) (by omega)
  intro z hz;subst z;exact take_run hw D h hs
theorem mid_run (hw : Small w C) (hc : Fixed m) (ho : m 22 = op) (hop : op ≤ 5)
    (hd : m 34 = d) (hfit : d+1 < 2^(w-1))
    (ht : Tape w C m (m 33) R) (hl : Below m (m 33) R) (hs : Room w m (middle C R op d)) :
    Trip edits w C 32 63 (30*R.length+37) m (fun z => Out w C m z (middle C R op d)) := by
  by_cases he : op < 4
  · rw [middle,if_pos he]
    apply (skip_lit hw hc (by omega) (by omega)).map (by omega)
    intro z hz;subst z;exact Same.empty (fun _ _ => rfl)
  rw [middle,if_neg he] at hs ⊢
  apply (copy_lit hw hc (by omega) (by omega) (by omega) ht.bounds.2).bind
    (t := 30*R.length+30) (by omega)
  rintro z ⟨f,h32,h36⟩
  have h33 := f 33 (by omega)
  have h35 := f 35 (by omega)
  have h : Readable w C z R d := by
    refine ⟨f.const hc,?_,?_,by omega,by omega⟩
    · rw [h32];exact ht.frame (fun i hi => f i (by omega))
    · unfold Below;rw [h35,h32];exact hl
  obtain ⟨hp,hb⟩ := hs
  simp only [List.length_cons,List.length_nil] at hb
  apply (insert_run hw R h (by omega) (by omega)).map le_rfl
  exact fun _ g => f.out g
theorem suffix_run (hw : Small w C) (hc : Fixed m) (ho : m 22 = op) (hop : op ≤ 5)
    (hd : m 34 = d) (hfit : d+1 < 2^(w-1))
    (ht : Tape w C m (m 17) D) (hl : Below m (m 17) D) (hs : Room w m (post C D op d)) :
    Trip edits w C 63 94 (48*D.length+21) m (fun z => Out w C m z (post C D op d)) := by
  apply (copy_post hw hc (by omega) (by omega) ht.bounds.2).bind (t := 48*D.length+5) (by omega)
  rintro z ⟨f,h32,h36⟩
  have h35 := f 35 (by omega)
  have h : Readable w C z D (trim op d) := by
    refine ⟨f.const hc,?_,?_,by rw [h36,ho,hd],?_⟩
    · rw [h32];exact ht.frame (fun i hi => f i (by omega))
    · unfold Below;rw [h35,h32];exact hl
    · unfold trim;split_ifs <;> omega
  apply (drop_run hw D h (by unfold Room;rw [h35];exact hs)).map le_rfl
  exact fun _ g => f.out g
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafEditFinal
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
variable {R : Desc} {op : ℕ}
def Time (D R : Desc) := 96*D.length + 30*R.length + 100
def Source (w : ℕ) (C : Corpus) (m : Mem) (p : ℕ) (D : Desc) (base : ℕ) :=
  Tape w C m p D ∧ p + 4*D.length < base
def Scratch (w : ℕ) (base : ℕ) (D : Desc) :=
  128 ≤ base ∧ base + 4*(D.length+2) < 2^(w-1)
def Installed (w : ℕ) (C : Corpus) (m z : Mem) (D : Desc) :=
  z 22 = m 31 ∧ Tape w C z (m 31) D ∧ Boundary m z (m 31) (m 31+4*D.length)
theorem combined (hw : Small w C) (hc : Fixed m) (ho : m 22 = op) (hop : op ≤ 5)
    (hd : m 34 = d) (hfit : d+1 < 2^(w-1))
    (hD : Source w C m (m 17) D (m 35)) (hR : Source w C m (m 33) R (m 35))
    (h32 : m 32 = m 17) (h36 : m 36 = d) (hs : Scratch w (m 35) D) :
    Trip edits w C 10 94 (96*D.length+30*R.length+69) m
      (fun z => Out w C m z (transform C D R op d)) := by
  have hsize := edit_size C D R op d
  unfold transform at hsize
  rw [List.length_append,List.length_append] at hsize
  obtain ⟨hp,hb⟩ := hs
  have h : Readable w C m D d := ⟨hc,by rw [h32];exact hD.1,by rw [h32];exact hD.2,h36,by omega⟩
  apply (prefix_run hw hc ho hop h ⟨hp,by omega⟩).bind (t := 48*D.length+30*R.length+58) (by omega)
  intro z f
  have h35 := f.2.1
  have h33 := f.1 33 (by omega)
  have hlen := hR.2
  apply (mid_run hw (f.fixed hp hc) ((f.1 22 (by omega)).trans ho) hop
    ((f.1 34 (by omega)).trans hd) hfit (by rw [h33];exact f.read hR.1 hR.2 : Tape w C z (z 33) R)
    (by unfold Below;omega) ⟨by omega,by omega⟩).bind (t := 48*D.length+21) (by omega)
  intro y g
  have fg := f.join g hp
  have hy := fg.2.1
  rw [List.length_append] at hy
  have h17 := fg.1 17 (by omega)
  have hlen' := hD.2
  apply (suffix_run hw (fg.fixed hp hc) ((fg.1 22 (by omega)).trans ho) hop
    ((fg.1 34 (by omega)).trans hd) hfit (by rw [h17];exact fg.read hD.1 hD.2 : Tape w C y (y 17) D)
    (by unfold Below;omega) ⟨by omega,by omega⟩).map le_rfl
  exact fun _ e => fg.join e hp
theorem edit_path (hw : Small w C) (hop : m 22 ≤ 5) (hd : m 34+1 < 2^(w-1))
    (hD : Source w C m (m 17) D (m 31)) (hR : Source w C m (m 33) R (m 31))
    (hs : Scratch w (m 31) D) :
    Trip edits w C 1 0 (Time D R) m
      (fun z => Installed w C m z (transform C D R (m 22) (m 34))) := by
  have hp := hs.1
  have hl := hs.2
  apply (begin_edit hw hD.1.bounds.2 (by omega : m 31 < _) hd).bind
    (t := 96*D.length+30*R.length+73) (by unfold Time;omega)
  rintro y ⟨f,hc,h35,h32,h36⟩
  have h17 := f 17 (by omega)
  have h33 := f 33 (by omega)
  have h31 := f 31 (by omega)
  have hD' : Source w C y (y 17) D (y 35) := by
    rw [h17,h35];exact ⟨hD.1.frame (fun i hi => f _ (by omega)),hD.2⟩
  have hR' : Source w C y (y 33) R (y 35) := by
    rw [h33,h35];exact ⟨hR.1.frame (fun i hi => f _ (by omega)),hR.2⟩
  apply (combined hw hc (f 22 (by omega)) hop (f 34 (by omega)) hd hD' hR' (by omega)
    h36 (by rw [h35];exact hs)).bind (t := 4) le_rfl
  intro z g
  have hg := g.2.1
  have hx := g.1 31 (by omega)
  apply (finished hw (g.fixed (by omega) hc) (by omega) (by omega)).map le_rfl
  rintro u ⟨k,hz,hu⟩
  have hsize := edit_size C D R (m 22) (m 34)
  have ha := g.2.2
  rw [h35] at ha
  refine ⟨by omega,?_,?_⟩
  · apply (ha.frame (z := u) (fun i hi hj => k i (by omega))).tape hp (by omega)
    rw [← h35,← hg,hz]
  · intro i hi
    exact (k _ (by omega)).trans ((g.1 _ (by omega)).trans (f _ (by omega)))
theorem edit_run {P : OracleProgram} {b exit : ℕ} {x : Config w}
    (hw : Small w C) (hP : placed P b (editCode b exit)) (hx : x.pc = b)
    (hop : regs x 22 ≤ 5) (hd : regs x 34+1 < 2^(w-1))
    (hD : Source w C (regs x) (regs x 17) D (regs x 31))
    (hR : Source w C (regs x) (regs x 33) R (regs x 31))
    (hs : Scratch w (regs x 31) D) :
    ∃ y, Sends P C Protect x y (Time D R) [] ∧ y.pc = exit ∧
      Installed w C (regs x) (regs y) (transform C D R (regs x 22) (regs x 34)) := by
  obtain ⟨y,z,hy,py,hz,h22,ht,hb⟩ := edit_path hw hop hd hD hR hs P _ (linked _ _ _ _ hP)
    (x := x) (by simpa [addr] using hx) (fun _ _ => rfl)
  refine ⟨y,hy,py,(hz 22 (by decide)).trans h22,ht.frame (fun i hi => hz i (by omega)),?_⟩
  intro i hi
  exact (hz _ (by omega)).trans (hb _ hi)
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafTicket
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
open Dispatch Fast ErrataBuckets
variable {R : Desc} {f : Link} {τ : Ticket} {db : List Entry} {pat : Word}
variable {P : OracleProgram} {b push : ℕ} {u : Config w}
theorem ticket_word (r p : Word) (t : Ticket) :
    action r p (lcp r p) t.op = (Ticket.read r p t).2.1 := by
  unfold action Ticket.read
  dsimp <;> (generalize t.op = n; match n with | 0 | 1 | 2 | 3 | 4 | _+5 => rfl)
theorem ticket_run (hw : Small w C) (hP : placed P b (editCode b push)) (hx : u.pc = b)
    (pick : Picked f τ u) (hop : τ.op ≤ 5) (hd : regs u 34 = cut db pat)
    (hfit : cut db pat + 1 < 2^(w-1))
    (hD : Source w C (regs u) (regs u 17) D (regs u 31))
    (hR : Source w C (regs u) (regs u 33) R (regs u 31))
    (hpat : spell C D = pat) (href : spell C R = ref db)
    (hs : Scratch w (regs u 31) D) :
    ∃ v, Runs P C u v (Time D R) [] ∧ v.pc = push ∧
      incoming ⟨u.mem 31,u.mem 23,u.mem 24⟩ v ∧
      (∀ i, Protect i → v.mem i = u.mem i) ∧
      ∃ E : Desc, Installed w C (regs u) (regs v) E ∧
        spell C E = (Ticket.read (ref db) pat τ).2.1 ∧ E.length ≤ D.length + 2 := by
  have ho : regs u 22 = τ.op := pick.1
  obtain ⟨v,hv,pv,e⟩ := edit_run hw hP hx (by omega) (by omega) hD hR hs
  refine ⟨v,hv.weaken (fun _ h => False.elim h) le_rfl,pv,?_,hv.last.2,_,e,?_,edit_size _ _ _ _ _⟩
  · exact ⟨BitVec.eq_of_toNat_eq e.1,hv.last.2 23 (by simp [Protect]),hv.last.2 24 (by simp [Protect])⟩
  rw [spelled,ho,hd,hpat,href]
  exact ticket_word _ _ _
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafClear
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
namespace Edit
variable {a b c d n k l u v : ℕ} {x y : Mem}
def Washed (m z : Mem) (p n : ℕ) :=
  ∀ i, i ≤ 31 ∨ 128 ≤ i → z i = if p ≤ i ∧ i < p+4*n then 0 else m i
theorem Washed.frame (hf : Washed m z p n) (h : Tape w C m (p+4*n) D) :
    Tape w C z (p+4*n) D := by
  have g : ∀ j, p+4*n ≤ j → 128 ≤ j → z j = m j := by
    intro j hj hk;rw [hf j (by omega),if_neg (by omega)]
  suffices ∀ q, p+4*n ≤ q → Tape w C m q D → Tape w C z q D from this _ le_rfl h
  clear h
  induction D with
  | nil =>
    intro q hq ht
    exact ⟨ht.1,ht.2.1,(g _ hq ht.1).trans ht.2.2⟩
  | cons s D ih =>
    intro q hq ht
    obtain ⟨hp,hk,hv,ho,hn,hg,hD⟩ := ht
    exact ⟨hp,(g _ hq hp).trans hk,(g _ (by omega) (by omega)).trans hv,
      (g _ (by omega) (by omega)).trans ho,(g _ (by omega) (by omega)).trans hn,hg,ih _ (by omega) hD⟩
theorem Washed.compose (f : Washed m z p 1) (g : Washed z y (p+4) n) :
    Washed m y p (n+1) := by
  intro i hi
  rw [g i hi,f i hi]
  split_ifs <;> first | rfl | omega
theorem clear_begin (hw : Small w C) (hp : m 31 < 2^(w-1)) :
    Trip edits w C 96 99 6 m (fun z =>
      (∀ i, i ≤ 31 ∨ 128 ≤ i → z i = m i) ∧ z 35 = m 31 ∧ z 60 = 0 ∧ z 61 = 1) := by
  have hb := wide hw
  apply Trip.write (i := 95) (d := 60) (op := (.sub 17 17)) (k := 97) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 96) (d := 61) (op := .one) (k := 98) (v := 1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 97) (d := 35) (op := (.add 31 60)) (k := 99) (v := m 31)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 35 by omega,show i ≠ 60 by omega,show i ≠ 61 by omega]
  · simp [Function.update_apply]
theorem clear_nil (hw : Small w C) (h0 : m 60 = 0) (h1 : m 61 = 1)
    (ht : Tape w C m (m 35) []) :
    Trip edits w C 99 0 10 m (fun z => Washed m z (m 35) 0) := by
  have hb := wide hw
  have hp := ht.bounds
  have hz := ht.2.2
  have hbig : 2^(w-1) < 2^w :=
    Nat.pow_lt_pow_right (by decide) (by have := hw.1;omega)
  apply Trip.write (i := 98) (d := 37) (op := (.load 35)) (k := 100) (v := 0)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0,h1,hz] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0,h1,hz] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 99) (r := 37) (s := 61) (yes := 108) (no := 101) (k := 108)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,hz]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,hz]) <;> omega
  · simp [Function.update_apply,h0,h1,hz] <;> first | omega | split <;> omega
  · decide
  apply Trip.write (i := 107) (d := 35) (op := (.add 35 61)) (k := 109) (v := m 35+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,h0,h1,hz] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,h0,h1,hz] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 108) (r := 37) (s := 61) (yes := 0) (no := 99) (k := 0)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,hz]) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,h0,h1,hz]) <;> omega
  · simp [Function.update_apply,h0,h1,hz] <;> first | omega | split <;> omega
  · decide
  apply Trip.stop
  intro i hi
  simp [Function.update_apply,show i ≠ 35 by omega,show i ≠ 37 by omega]
theorem clear_cons (hw : Small w C) (h0 : m 60 = 0) (h1 : m 61 = 1)
    (ht : Tape w C m (m 35) (s::D)) :
    Trip edits w C 99 99 24 m (fun z =>
      Washed m z (m 35) 1 ∧ z 35 = m 35+4 ∧ z 60 = 0 ∧ z 61 = 1) := by
  have hb := wide hw
  obtain ⟨hp,hk,_,_,_,hg,hD⟩ := ht
  have h := hg.bounds hw
  have hl := hD.bounds
  apply Trip.write (i := 98) (d := 37) (op := (.load 35)) (k := 100) (v := tag s)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 99) (r := 37) (s := 61) (yes := 108) (no := 101) (k := 101)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hk,h0,h1]) <;> (try split_ifs) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hk,h0,h1]) <;> (try split_ifs) <;> omega
  · simp [Function.update_apply,hk,h0,h1] <;> (try split_ifs) <;> omega
  · decide
  apply Trip.put (i := 100) (d := 35) (v := 60) (k := 102) (p := m 35+0) (q := 0)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 101) (d := 35) (op := (.add 35 61)) (k := 103) (v := m 35+1)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 102) (d := 35) (v := 60) (k := 104) (p := m 35+1) (q := 0)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 103) (d := 35) (op := (.add 35 61)) (k := 105) (v := m 35+2)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 104) (d := 35) (v := 60) (k := 106) (p := m 35+2) (q := 0)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 105) (d := 35) (op := (.add 35 61)) (k := 107) (v := m 35+3)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.put (i := 106) (d := 35) (v := 60) (k := 108) (p := m 35+3) (q := 0)
  · rfl
  · decide
  · decide
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.write (i := 107) (d := 35) (op := (.add 35 61)) (k := 109) (v := m 35+4)
  · rfl
  · simp [Protect]
  · simp [Op.safe,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · simp [Op.eval,Function.update_apply,hk,h0,h1] <;> first | omega | split_ifs <;> omega
  · omega
  · decide
  apply Trip.branch (i := 108) (r := 37) (s := 61) (yes := 0) (no := 99) (k := 99)
  · rfl
  · decide
  · decide
  · have := hw.1; omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hk,h0,h1]) <;> (try split_ifs) <;> omega
  · have hw0 := hw.1; (try simp [Function.update_apply,hk,h0,h1]) <;> (try split_ifs) <;> omega
  · simp [Function.update_apply,hk,h0,h1] <;> (try split_ifs) <;> omega
  · decide
  apply Trip.stop
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    simp [Function.update_apply,show i ≠ 35 by omega,show i ≠ 37 by omega]
    split_ifs <;> first | rfl | omega
  all_goals simp [Function.update_apply,h0,h1] <;> (try split_ifs) <;> omega
theorem clear_loop (hw : Small w C) (h0 : m 60 = 0) (h1 : m 61 = 1)
    (ht : Tape w C m (m 35) D) :
    Trip edits w C 99 0 (24*D.length+10) m (fun z => Washed m z (m 35) D.length) := by
  induction D generalizing m with
  | nil => exact clear_nil hw h0 h1 ht
  | cons s D ih =>
    simp only [List.length_cons]
    apply (clear_cons hw h0 h1 ht).bind (t := 24*D.length+10) (by omega)
    rintro z ⟨g,h35,h60,h61⟩
    have hz : Tape w C z (z 35) D := by rw [h35];exact g.frame ht.2.2.2.2.2.2
    apply (ih h60 h61 hz).map le_rfl
    intro u hu
    rw [h35] at hu
    exact g.compose hu
theorem clear_path (hw : Small w C) (ht : Tape w C m (m 31) D) :
    Trip edits w C 96 0 (24*D.length+16) m (fun z => Washed m z (m 31) D.length) := by
  apply (clear_begin hw ht.bounds.2).bind (t := 24*D.length+10) (by omega)
  rintro z ⟨f,h35,h0,h1⟩
  have hz : Tape w C z (z 35) D := by rw [h35];exact ht.frame (fun i hi => f _ (by omega))
  apply (clear_loop hw h0 h1 hz).map le_rfl
  intro u hu i hi
  rw [hu i hi,h35,f _ hi]
variable {P : OracleProgram} {b exit : ℕ} {x : Config w}
theorem clear_run (hw : Small w C) (hP : placed P b (clearCode b exit)) (hx : x.pc = b)
    (ht : Tape w C (regs x) (regs x 31) D) :
    ∃ y, Sends P C Protect x y (24*D.length+17) [] ∧ y.pc = exit ∧
      Washed (regs x) (regs y) (regs x 31) D.length := by
  have h0 : P[x.pc]? = some (.word (.jmp (addr (b+1) exit 96))) := by
    rw [hx];exact hP 0 (by simp [clearCode])
  have h1 : TableLayout P edits (addr (b+1) exit) := by
    apply linked
    intro i hi
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact hP (i+1) (by simp [clearCode,hi])
  let u := {x with pc := addr (b+1) exit 96}
  have hu : Sends P C Protect x u 1 [] := jump h0
  obtain ⟨y,z,hy,py,hz,g⟩ := clear_path hw ht P _ h1 (x := u) rfl (fun _ _ => rfl)
  refine ⟨y,(hu.chain hy).weaken (fun _ h => h) (by omega),py,?_⟩
  intro i hi
  exact (hz i (by omega)).trans (g _ hi)
theorem Washed.restored {u : Mem} (h : Washed z y (u 31) D.length)
    (hinst : Tape w C z (u 31) D ∧ Boundary u z (u 31) (u 31+4*D.length))
    (hzero : ∀ i, u 31 ≤ i → i ≤ u 31 + 4*D.length → u i = 0) :
    ∀ i ≥ 128, y i = u i := by
  intro i hi
  rw [h _ (by omega)]
  by_cases hl : i < u 31
  · rw [if_neg (by omega)];exact hinst.2 _ (by omega)
  by_cases he : u 31 + 4*D.length < i
  · rw [if_neg (by omega)];exact hinst.2 _ (by omega)
  rw [hzero i (by omega) (by omega)]
  split
  · rfl
  have hend : i = u 31 + 4*D.length := by omega
  rw [hend]
  suffices ∀ (p : ℕ) (E : Desc), Tape w C z p E → z (p+4*E.length) = 0 from this _ _ hinst.1
  intro p E
  induction E generalizing p with
  | nil =>
    intro ht
    simp only [List.length_nil,mul_zero,add_zero]
    exact ht.2.2
  | cons s E ih =>
    intro ht
    rw [List.length_cons,show p+4*(E.length+1)=p+4+4*E.length by omega]
    exact ih _ ht.2.2.2.2.2.2
end Edit
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- DispatchHooks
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
def scratchRead : List Instr :=
  [.add 1 26 26, .add 2 1 1, .add 2 2 1, .add 2 18 2, .load 2 2, .sub 1 20 25, .add 1 2 1, .load 31 1]
theorem scratchRead_run (C : Corpus) {addr ptr target : ℕ}
    (hp : s4b_AtO P b scratchRead) (pc : x.pc = b) (hs : Stack x i j p)
    (ha : (x.mem 18).toNat = addr) (lo : 128 ≤ addr) (fit : addr+6 < 2^w)
    (header : (x.mem (addr+6)).toNat = ptr) (hptr : 128 ≤ ptr) (cap : ptr+(p-i) < 2^w)
    (targetAddress : (x.mem (ptr+(p-i))).toNat = target) :
    ∃ y, Runs P C x y 8 [] ∧ y.pc = b+8 ∧ (y.mem 31).toNat = target ∧ Protected (30::kept) x y := by
  have one := hs.one
  have spBound := hs.2.1
  have top := hs.ptr
  have base : (x.mem 25).toNat = i := hs.2.2.2.2.1
  have h0 : P[x.pc]? = some (.word (.add 1 26 26)) := by
    rw [pc];exact hp 0 (by simp [scratchRead])
  obtain ⟨v0,r0,p0,m0,f0⟩ := add (x := x) C h0
  have a0 : (v0.mem 1).toNat = 2 := by
    rw [m0,MachineLemmas.toNat_add_of_lt _ _ (by rw [one];omega),one]
  have h1 : P[v0.pc]? = some (.word (.add 2 1 1)) := by
    rw [p0, pc];exact hp 1 (by simp [scratchRead])
  obtain ⟨v1,r1,p1,m1,f1⟩ := add (x := v0) C h1
  have a1 : (v1.mem 2).toNat = 4 := by
    rw [m1,MachineLemmas.toNat_add_of_lt _ _ (by rw [a0];omega),a0]
  have h2 : P[v1.pc]? = some (.word (.add 2 2 1)) := by
    rw [p1, p0, pc];exact hp 2 (by simp [scratchRead])
  obtain ⟨v2,r2,p2,m2,f2⟩ := add (x := v1) C h2
  rw [f1 1 (by decide)] at m2
  have a2 : (v2.mem 2).toNat = 6 := by
    rw [m2,MachineLemmas.toNat_add_of_lt _ _ (by rw [a0,a1];omega),a0,a1]
  have h3 : P[v2.pc]? = some (.word (.add 2 18 2)) := by
    rw [p2, p1, p0, pc];exact hp 3 (by simp [scratchRead])
  obtain ⟨v3,r3,p3,m3,f3⟩ := add (x := v2) C h3
  rw [f2 18 (by decide), f1 18 (by decide), f0 18 (by decide)] at m3
  have a3 : (v3.mem 2).toNat = addr+6 := by
    rw [m3,MachineLemmas.toNat_add_of_lt _ _ (by rw [ha,a2];omega),ha,a2]
  have h4 : P[v3.pc]? = some (.word (.load 2 2)) := by
    rw [p3, p2, p1, p0, pc];exact hp 4 (by simp [scratchRead])
  obtain ⟨v4,r4,p4,m4,f4⟩ := load (x := v3) C h4
  have a4 : (v4.mem 2).toNat = ptr := by
    rw [m4,a3,f3 (addr+6) (by omega), f2 (addr+6) (by omega), f1 (addr+6) (by omega), f0 (addr+6) (by omega),header]
  have h5 : P[v4.pc]? = some (.word (.sub 1 20 25)) := by
    rw [p4, p3, p2, p1, p0, pc];exact hp 5 (by simp [scratchRead])
  obtain ⟨v5,r5,p5,m5,f5⟩ := sub (x := v4) C h5
  rw [f4 20 (by decide), f3 20 (by decide), f2 20 (by decide), f1 20 (by decide), f0 20 (by decide)] at m5
  rw [f4 25 (by decide), f3 25 (by decide), f2 25 (by decide), f1 25 (by decide), f0 25 (by decide)] at m5
  have a5 : (v5.mem 1).toNat = p-i := by
    rw [m5,MachineLemmas.toNat_sub_of_le _ _ (by rw [top,base];omega),top,base]
  have h6 : P[v5.pc]? = some (.word (.add 1 2 1)) := by
    rw [p5, p4, p3, p2, p1, p0, pc];exact hp 6 (by simp [scratchRead])
  obtain ⟨v6,r6,p6,m6,f6⟩ := add (x := v5) C h6
  rw [f5 2 (by decide)] at m6
  have a6 : (v6.mem 1).toNat = ptr+(p-i) := by
    rw [m6,MachineLemmas.toNat_add_of_lt _ _ (by rw [a4,a5];omega),a4,a5]
  have h7 : P[v6.pc]? = some (.word (.load 31 1)) := by
    rw [p6, p5, p4, p3, p2, p1, p0, pc];exact hp 7 (by simp [scratchRead])
  obtain ⟨v7,r7,p7,m7,f7⟩ := load (x := v6) C h7
  have a7 : (v7.mem 31).toNat = target := by
    rw [m7,a6,f6 (ptr+(p-i)) (by omega), f5 (ptr+(p-i)) (by omega), f4 (ptr+(p-i)) (by omega), f3 (ptr+(p-i)) (by omega), f2 (ptr+(p-i)) (by omega), f1 (ptr+(p-i)) (by omega), f0 (ptr+(p-i)) (by omega),targetAddress]
  refine ⟨_,(((((((r0.emptyLeft r1).emptyLeft r2).emptyLeft r3).emptyLeft r4).emptyLeft r5).emptyLeft r6).emptyLeft r7),by rw [p7, p6, p5, p4, p3, p2, p1, p0, pc],a7,?_⟩
  intro z hz
  simp [kept] at hz
  rw [f7 z (by omega), f6 z (by omega), f5 z (by omega), f4 z (by omega), f3 z (by omega), f2 z (by omega), f1 z (by omega), f0 z (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
structure Labels where
  flat : ℕ
  writer : ℕ
  deep : ℕ
  emitPC : ℕ
  scratch : ℕ
  second : ℕ
  branch : ℕ
  probe : ℕ
  tail : ℕ
  setup : ℕ
  splice : ℕ
structure Hooks (P : OracleProgram) (a : Ports) (l : Labels) : Prop where
  start : StartCode P a l.flat l.writer l.deep l.emitPC
  resume : s4b_AtO P a.resume (classifyTable l.scratch a.done)
  scratch : s4b_AtO P l.scratch scratchRead
  clear : placed P (l.scratch+8) (Leaf.Edit.clearCode (l.scratch+8) l.second)
  init : s4b_AtO P l.second cmpSetup
  compare : placed P (l.second+2) (Leaf.cmpCode (l.second+2) l.branch)
  branch : s4b_AtO P l.branch (branchMode l.branch l.setup l.probe)
  probe : placed P l.probe (Leaf.Edit.probeCode l.probe l.tail)
  tail : s4b_AtO P l.tail (finishMode l.setup)
  setup : s4b_AtO P l.setup setupPick
  pick : s4b_AtO P (l.setup+9) (pickCode (l.setup+9) l.splice a.done)
  splice : placed P l.splice (Leaf.Edit.editCode l.splice a.push)
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- DispatchPlacement
section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Instr)
open Native RankRAM
def absolute (b : ℕ) : Ports := ⟨b, b+503, b+1570, b+1583, b+1597, b+1600⟩
def labelsAt (b : ℕ) : Labels :=
  ⟨b+5,b+255,b+265,b+453,b+508,b+844,b+1032,b+1048,b+1201,b+1204,b+1243⟩
def ordinary (xs : List Instr) := xs.map Instruction.word
theorem ordinary_at {P : OracleProgram} {b : ℕ} {xs : List Instr}
    (here : Build.At P b (ordinary xs)) : s4b_AtO P b xs := by
  intro i hi
  unfold ordinary at here
  have h := here i (by rw [List.length_map];exact hi)
  rw [List.getElem_map] at h; exact h
def section0 (a : Ports) (l : Labels) : OracleProgram := ordinary (classifyTable l.deep l.flat)
def section1 (a : Ports) (l : Labels) : OracleProgram := Leaf.leafCode l.flat l.writer
def section2 (a : Ports) (l : Labels) : OracleProgram := ordinary (leafWrite l.writer a.resume)
def section3 (a : Ports) (l : Labels) : OracleProgram := ordinary (cmpSetup)
def section4 (a : Ports) (l : Labels) : OracleProgram := Leaf.cmpCode (l.deep+2) l.emitPC
def section5 (a : Ports) (l : Labels) : OracleProgram := ordinary (primaryCode l.emitPC a.resume)
def section6 (a : Ports) (l : Labels) : OracleProgram := ordinary (classifyTable l.scratch a.done)
def section7 (a : Ports) (l : Labels) : OracleProgram := ordinary (scratchRead)
def section8 (a : Ports) (l : Labels) : OracleProgram := Leaf.Edit.clearCode (l.scratch+8) l.second
def section9 (a : Ports) (l : Labels) : OracleProgram := ordinary (cmpSetup)
def section10 (a : Ports) (l : Labels) : OracleProgram := Leaf.cmpCode (l.second+2) l.branch
def section11 (a : Ports) (l : Labels) : OracleProgram := ordinary (branchMode l.branch l.setup l.probe)
def section12 (a : Ports) (l : Labels) : OracleProgram := Leaf.Edit.probeCode l.probe l.tail
def section13 (a : Ports) (l : Labels) : OracleProgram := ordinary (finishMode l.setup)
def section14 (a : Ports) (l : Labels) : OracleProgram := ordinary (setupPick)
def section15 (a : Ports) (l : Labels) : OracleProgram := ordinary (pickCode (l.setup+9) l.splice a.done)
def section16 (a : Ports) (l : Labels) : OracleProgram := Leaf.Edit.editCode l.splice a.push
def section17 (a : Ports) (l : Labels) : OracleProgram := ordinary (save kept ++ invoke a.enter)
def section18 (a : Ports) (l : Labels) : OracleProgram := ordinary (unwind kept ++ advance a.resume)
def section19 (a : Ports) (l : Labels) : OracleProgram := ordinary (close a.pop a.exit)
def block19 (a : Ports) (l : Labels) := section19 a l
def block18 (a : Ports) (l : Labels) := section18 a l ++ block19 a l
def block17 (a : Ports) (l : Labels) := section17 a l ++ block18 a l
def block16 (a : Ports) (l : Labels) := section16 a l ++ block17 a l
def block15 (a : Ports) (l : Labels) := section15 a l ++ block16 a l
def block14 (a : Ports) (l : Labels) := section14 a l ++ block15 a l
def block13 (a : Ports) (l : Labels) := section13 a l ++ block14 a l
def block12 (a : Ports) (l : Labels) := section12 a l ++ block13 a l
def block11 (a : Ports) (l : Labels) := section11 a l ++ block12 a l
def block10 (a : Ports) (l : Labels) := section10 a l ++ block11 a l
def block9 (a : Ports) (l : Labels) := section9 a l ++ block10 a l
def block8 (a : Ports) (l : Labels) := section8 a l ++ block9 a l
def block7 (a : Ports) (l : Labels) := section7 a l ++ block8 a l
def block6 (a : Ports) (l : Labels) := section6 a l ++ block7 a l
def block5 (a : Ports) (l : Labels) := section5 a l ++ block6 a l
def block4 (a : Ports) (l : Labels) := section4 a l ++ block5 a l
def block3 (a : Ports) (l : Labels) := section3 a l ++ block4 a l
def block2 (a : Ports) (l : Labels) := section2 a l ++ block3 a l
def block1 (a : Ports) (l : Labels) := section1 a l ++ block2 a l
def block0 (a : Ports) (l : Labels) := section0 a l ++ block1 a l
def machine (b : ℕ) : OracleProgram := block0 (absolute b) (labelsAt b)
private theorem size0 (a : Ports) (l : Labels) : (section0 a l).length = 5 := rfl
private theorem size1 (a : Ports) (l : Labels) : (section1 a l).length = 250 := rfl
private theorem size2 (a : Ports) (l : Labels) : (section2 a l).length = 10 := rfl
private theorem size3 (a : Ports) (l : Labels) : (section3 a l).length = 2 := rfl
private theorem size4 (a : Ports) (l : Labels) : (section4 a l).length = 186 := rfl
private theorem size5 (a : Ports) (l : Labels) : (section5 a l).length = 50 := rfl
private theorem size6 (a : Ports) (l : Labels) : (section6 a l).length = 5 := rfl
private theorem size7 (a : Ports) (l : Labels) : (section7 a l).length = 8 := rfl
private theorem size8 (a : Ports) (l : Labels) : (section8 a l).length = 328 := rfl
private theorem size9 (a : Ports) (l : Labels) : (section9 a l).length = 2 := rfl
private theorem size10 (a : Ports) (l : Labels) : (section10 a l).length = 186 := rfl
private theorem size11 (a : Ports) (l : Labels) : (section11 a l).length = 16 := rfl
private theorem size12 (a : Ports) (l : Labels) : (section12 a l).length = 153 := rfl
private theorem size13 (a : Ports) (l : Labels) : (section13 a l).length = 3 := rfl
private theorem size14 (a : Ports) (l : Labels) : (section14 a l).length = 9 := rfl
private theorem size15 (a : Ports) (l : Labels) : (section15 a l).length = 30 := rfl
private theorem size16 (a : Ports) (l : Labels) : (section16 a l).length = 327 := rfl
private theorem size17 (a : Ports) (l : Labels) : (section17 a l).length = 13 := rfl
private theorem size18 (a : Ports) (l : Labels) : (section18 a l).length = 14 := rfl
private theorem size19 (a : Ports) (l : Labels) : (section19 a l).length = 3 := rfl
theorem machine_length (b : ℕ) : (machine b).length = 1600 := by
  simp only [machine,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,List.length_append,size0,size1,size2,size3,size4,size5,size6,size7,size8,size9,size10,size11,size12,size13,size14,size15,size16,size17,size18,size19]
theorem placed_machine {P : OracleProgram} {b : ℕ} (body : Build.At P b (machine b)) :
    Installed P (absolute b) ∧ Hooks P (absolute b) (labelsAt b) := by
  let a := absolute b
  let l := labelsAt b
  have h0 : Build.At P b (block0 a l) := body
  unfold block0 at h0
  have c0 : s4b_AtO P (b+0) (classifyTable l.deep l.flat) := ordinary_at h0.left
  have h1 : Build.At P (b+5) (block1 a l) := h0.right
  unfold block1 at h1
  have c1 : placed P (b+5) (Leaf.leafCode l.flat l.writer) := h1.left
  have h2 : Build.At P (b+255) (block2 a l) := h1.right
  unfold block2 at h2
  have c2 : s4b_AtO P (b+255) (leafWrite l.writer a.resume) := ordinary_at h2.left
  have h3 : Build.At P (b+265) (block3 a l) := h2.right
  unfold block3 at h3
  have c3 : s4b_AtO P (b+265) (cmpSetup) := ordinary_at h3.left
  have h4 : Build.At P (b+267) (block4 a l) := h3.right
  unfold block4 at h4
  have c4 : placed P (b+267) (Leaf.cmpCode (l.deep+2) l.emitPC) := h4.left
  have h5 : Build.At P (b+453) (block5 a l) := h4.right
  unfold block5 at h5
  have c5 : s4b_AtO P (b+453) (primaryCode l.emitPC a.resume) := ordinary_at h5.left
  have h6 : Build.At P (b+503) (block6 a l) := h5.right
  unfold block6 at h6
  have c6 : s4b_AtO P (b+503) (classifyTable l.scratch a.done) := ordinary_at h6.left
  have h7 : Build.At P (b+508) (block7 a l) := h6.right
  unfold block7 at h7
  have c7 : s4b_AtO P (b+508) (scratchRead) := ordinary_at h7.left
  have h8 : Build.At P (b+516) (block8 a l) := h7.right
  unfold block8 at h8
  have c8 : placed P (b+516) (Leaf.Edit.clearCode (l.scratch+8) l.second) := h8.left
  have h9 : Build.At P (b+844) (block9 a l) := h8.right
  unfold block9 at h9
  have c9 : s4b_AtO P (b+844) (cmpSetup) := ordinary_at h9.left
  have h10 : Build.At P (b+846) (block10 a l) := h9.right
  unfold block10 at h10
  have c10 : placed P (b+846) (Leaf.cmpCode (l.second+2) l.branch) := h10.left
  have h11 : Build.At P (b+1032) (block11 a l) := h10.right
  unfold block11 at h11
  have c11 : s4b_AtO P (b+1032) (branchMode l.branch l.setup l.probe) := ordinary_at h11.left
  have h12 : Build.At P (b+1048) (block12 a l) := h11.right
  unfold block12 at h12
  have c12 : placed P (b+1048) (Leaf.Edit.probeCode l.probe l.tail) := h12.left
  have h13 : Build.At P (b+1201) (block13 a l) := h12.right
  unfold block13 at h13
  have c13 : s4b_AtO P (b+1201) (finishMode l.setup) := ordinary_at h13.left
  have h14 : Build.At P (b+1204) (block14 a l) := h13.right
  unfold block14 at h14
  have c14 : s4b_AtO P (b+1204) (setupPick) := ordinary_at h14.left
  have h15 : Build.At P (b+1213) (block15 a l) := h14.right
  unfold block15 at h15
  have c15 : s4b_AtO P (b+1213) (pickCode (l.setup+9) l.splice a.done) := ordinary_at h15.left
  have h16 : Build.At P (b+1243) (block16 a l) := h15.right
  unfold block16 at h16
  have c16 : placed P (b+1243) (Leaf.Edit.editCode l.splice a.push) := h16.left
  have h17 : Build.At P (b+1570) (block17 a l) := h16.right
  unfold block17 at h17
  have c17 : s4b_AtO P (b+1570) (save kept ++ invoke a.enter) := ordinary_at h17.left
  have h18 : Build.At P (b+1583) (block18 a l) := h17.right
  unfold block18 at h18
  have c18 : s4b_AtO P (b+1583) (unwind kept ++ advance a.resume) := ordinary_at h18.left
  have h19 : Build.At P (b+1597) (block19 a l) := h18.right
  have c19 : s4b_AtO P (b+1597) (close a.pop a.exit) := ordinary_at h19
  exact ⟨⟨c17,c18,c19⟩,⟨c0,c1,c2,c3,c4,c5⟩,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- ConcreteLink
section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2700000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open StaticErrataOracleIndex.Build (publish stage)
open Dispatch (absolute machine labelsAt)
def indexPart (body : OracleProgram) := stage 28 40 ++ (body ++ publish (40+body.length))
def readPC (body : OracleProgram) := 64 + body.length
def visitPC (body : OracleProgram) := readPC body + 31
def assembledCode (body : OracleProgram) := linked (indexPart body) (machine (visitPC body))
theorem read_eq (body : OracleProgram) : 28+(indexPart body).length = readPC body := by
  have stageLen : (stage 28 40).length = 12 := rfl
  have publishLen : (publish (40+body.length)).length = 24 := rfl
  unfold indexPart readPC
  rw [List.length_append,List.length_append,stageLen,publishLen];omega
theorem actual (body : OracleProgram) :
    let P := assembledCode body
    let b := visitPC body
    let a := absolute b
    At P 28 (stage 28 40) ∧ At P 40 body ∧
    At P (40+body.length) (publish (40+body.length)) ∧
    P[readPC body]? = some (.word (.read 13)) ∧
    At P (readPC body+1) (preamble a.enter) ∧
    Dispatch.Installed P a ∧ Dispatch.Hooks P a (labelsAt b) ∧
    At P a.exit (cleanup (readPC body)) := by
  intro P b a
  obtain ⟨_,mid,read,pre,visit,post⟩ := linked_at (indexPart body) (machine b)
  have sect : StaticErrataOracleIndex.Build.At P 28
      (stage 28 40 ++ (body ++ publish (40+body.length))) := mid
  rw [read_eq] at read pre visit post
  obtain ⟨installed,hooks⟩ := Dispatch.placed_machine (P:=P) (b:=b) visit
  rw [Dispatch.machine_length] at post
  exact ⟨sect.left,sect.right.left,sect.right.right,read,pre,installed,hooks,post⟩
theorem concrete_layer (body : OracleProgram) (d b s e : ℕ) (I : Image)
    (hd : 20 ≤ d)
    (make : Indexing (assembledCode body) (40+body.length) d b e I)
    (localOps : Dispatch.Hooks (assembledCode body) (absolute (visitPC body)) (labelsAt (visitPC body)) →
      Hooks (assembledCode body) (absolute (visitPC body)) d s e I) :
    LayerProgram (assembledCode body) 105 (factor (b+26+8+18) (3*s+30+41) e) e d := by
  obtain ⟨stageAt,_,out,read,pre,control,lets,post⟩ := actual body
  have populate := populate_index hd out make
  have last : 40 + body.length + 24 = readPC body := by unfold readPC;omega
  rw [last] at populate
  have build := stage_constructor (by omega : 5 ≤ d) stageAt populate
  have main := driver_of_hooks (by omega : 5 ≤ d) control (localOps lets)
  have kernel := driver_kernel _ _ _ _ _ _ _ main
  have input := (linked_at (indexPart body) (machine (visitPC body))).1
  have ready := build_from_trace _ _ _ _ _ _ _ (by omega : 5 ≤ d) input build
  exact layer_of_kernel _ _ _ _ _ _ _ _ _ (by omega) read pre post ready kernel
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- DispatchResume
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
theorem Router.frame {tree : Tree} {f : Link} {pos : Route → ℕ} {dir : Directory} {rs : List ℕ}
    (h : Router w p x.mem tree f pos dir) (g : Protected rs x y) :
    Router w p y.mem tree f pos dir := by
  obtain ⟨lo,bound,small,tape,records⟩ := h
  refine ⟨lo,bound,small,?_,?_⟩
  · intro j hj;rw [g _ (by right;omega)];exact tape j hj
  · intro q
    obtain ⟨hl,fit,hr⟩ := records q
    refine ⟨hl,fit,?_⟩
    intro j hj;rw [g _ (by right;omega)];exact hr j hj
def RouteImage (edit : Bool) (k : ℕ) (db : List Entry) (f : Link) (addr : ℕ) (x : Config w) :=
  (x.mem 18).toNat = addr ∧ 128 ≤ addr ∧ addr+5 < 2^w ∧
  (x.mem (addr+5)).toNat = (ref db).length ∧
  ∀ m, m = 2 ∨ m = 3 ∨ m = 4 → ∃ pos,
    Router w (x.mem (addr+m)).toNat x.mem (selectTree db m) f pos (directory edit k db m)
theorem RouteImage.frame {edit : Bool} {k addr : ℕ} {db : List Entry} {f : Link}
    (h : RouteImage edit k db f addr x) (g : Protected kept x y) : RouteImage edit k db f addr y := by
  obtain ⟨a,lo,fit,hr,routers⟩ := h
  refine ⟨by rw [g _ (by simp [kept]),a],lo,fit,by rw [g _ (by right;omega),hr],?_⟩
  intro m hm
  obtain ⟨pos,tree⟩ := routers m hm
  rw [g _ (by right;omega)]
  exact ⟨pos,tree.frame g⟩
def Routed (edit : Bool) (k : ℕ) (db : List Entry) (pat : Word) (f : Link)
    (idx splice done : ℕ) (y : Config w) :=
  Chosen f (menu edit k db pat) idx splice done y
theorem selected_run {edit : Bool} {k addr idx flag done : ℕ} {db : List Entry} {pat : Word}
    {f : Link} (C : Corpus)
    (init : s4b_AtO P b setupPick) (pick : s4b_AtO P (b+9) (pickCode (b+9) exit done))
    (pc : x.pc = b) (stack : Stack x i j p) (ne : db ≠ [])
    (image : RouteImage edit k db f addr x) (ready : ModeReady db pat x)
    (hi : (x.mem 21).toNat = idx) (hf : (x.mem 30).toNat = flag)
    (fi : idx < 2^(w-1)) (small : routeKey db pat (mode db pat) < 2^(w-1)) :
    ∃ y, Runs P C x y (9*depth db.length+27) [] ∧ Routed edit k db pat f idx exit done y ∧
      (y.mem 33).toNat = flag ∧ Protected (31::34::kept) x y := by
  obtain ⟨ha,lo,fit,_,tables⟩ := image
  have hm := which_mode db pat
  obtain ⟨pos,tree⟩ := tables _ hm
  obtain ⟨u,hu,pu,ru,ptr,iu,uf,fu⟩ := setupPick_run C init pc stack ha lo (by omega) hi hf
    ready.1 ready.2 (ptr := (x.mem (addr+mode db pat)).toNat) rfl
  obtain ⟨y,hy,py,fy⟩ := pick_run C pick pu (tree.frame fu) (fu.stack stack) ru ptr iu fi small
  rw [vector_eq edit k db pat ne] at py
  have cap := vector_steps db (mode db pat) (routeKey db pat (mode db pat))
  refine ⟨y,(hu.emptyLeft hy).weaken (by omega),py,by rw [fy _ (by simp),uf],?_⟩
  apply fu.join
  intro z hz;apply fy;simp [kept] at hz ⊢;omega
theorem menu_head {edit : Bool} {k : ℕ} {db : List Entry} {pat : Word}
    {s : Request} {pre post : List Request} (h : siblings edit (k+1,pat,db) = pre ++ s :: post) :
    ∃ ticket, (menu edit k db pat)[pre.length]? = some ticket ∧ Ticket.read (ref db) pat ticket = s := by
  have e : (siblings edit (k+1,pat,db))[pre.length]? = some s := by
    rw [h,List.getElem?_append_right le_rfl];simp
  rw [← menu_read,List.getElem?_map] at e
  exact Option.map_eq_some_iff.mp e
theorem menu_limit {edit : Bool} {k : ℕ} {db : List Entry} {pat : Word} :
    (menu edit k db pat).length = (siblings edit (k+1,pat,db)).length := by
  rw [← menu_read,List.length_map]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter S2 S2b StaticRank
open ErrataCosts DescLCE
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
variable {b exit : ℕ}
theorem classified_both {D E : Desc} {db : List Entry} (hw : Leaf.Small w C)
    (start : s4b_AtO P b cmpSetup) (hp : placed P (b+2) (Leaf.cmpCode (b+2) exit))
    (pc : x.pc = b) (zero : x.mem 27 = 0)
    (queryTape : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 17) D)
    (refTape : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 30) E)
    (href : Leaf.spell C E = ref db) (hl : (Leaf.spell C D).length < 2^w) :
    ∃ y, Runs P C x y (96*(D.length+E.length)+86) [] ∧ y.pc = exit ∧
      Classified db (Leaf.spell C D) y ∧ Protected (30::31::kept) x y := by
  obtain ⟨u,hu,pu,up,ur,fu⟩ := cmp_setup C start pc zero
  have same : ∀ i ≥ 128, Leaf.regs u i = Leaf.regs x i := by
    intro i hi;unfold Leaf.regs;rw [fu _ (by omega) (by omega)]
  have tape1 := queryTape.frame same
  have tape2 := refTape.frame same
  rw [show Leaf.regs x 17 = Leaf.regs u 32 by unfold Leaf.regs;rw [up]] at tape1
  rw [show Leaf.regs x 30 = Leaf.regs u 33 by unfold Leaf.regs;rw [ur]] at tape2
  obtain ⟨y,hy,py,fy,low,cls⟩ := Leaf.cmp_run hw hp pu tape1 tape2 hl
  rw [href] at low cls
  have hy' : Runs P C u y (96*(D.length+E.length)+84) [] :=
    hy.weaken (fun _ h => h.elim) le_rfl
  refine ⟨y,(hu.emptyLeft hy').weaken (by omega),py,?_,?_⟩
  · change Leaf.regs y 34 = _ ∧ Leaf.regs y 35 ≤ _ ∧ (Leaf.regs y 35 = _ ↔ _)
    rw [low,cls,ad_lcp_comm,cut]
    refine ⟨rfl,?_,?_⟩
    · unfold clsW;split <;> try split
      all_goals decide
    · rw [ad_lcp_comm (ref db),← isPreW_iff_lcp]
      unfold clsW;split <;> simp_all only [if_pos,if_neg] <;> split <;> simp_all
  · intro i hi
    simp [kept] at hi
    rw [fy i (by omega) (by omega),fu i (by omega) (by omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def dispatchTime (n d h : ℕ) := 96*(d+h) + 30*d + 9*depth n + 158
def RouteData (edit : Bool) (k : ℕ) (db : List Entry) (f : Link) (addr : ℕ)
    (D E : Desc) (C : Corpus) (x : Config w) :=
  RouteImage edit k db f addr x ∧
  Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 17) D ∧
  Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 30) E ∧ Leaf.spell C E = ref db ∧
  (ref db).length < 2^(w-1) ∧ (Leaf.spell C D).length < 2^w ∧
  routeKey db (Leaf.spell C D) (mode db (Leaf.spell C D)) < 2^(w-1)
theorem dispatch_run {k addr idx : ℕ} {db : List Entry} {D E : Desc}
    {a : Ports} {l : Labels} {edit : Bool} {f : Link}
    (hw : Leaf.Small w C) (code : Hooks P a l) (pc : x.pc = l.second)
    (stack : Stack x i j p) (ne : db ≠ [])
    (data : RouteData edit k db f addr D E C x)
    (hi : (x.mem 21).toNat = idx) (fi : idx < 2^(w-1)) :
    ∃ y, Runs P C x y (dispatchTime db.length D.length E.length) [] ∧
      Routed edit k db (Leaf.spell C D) f idx l.splice a.done y ∧ y.mem 33 = x.mem 30 ∧
      (y.mem 34).toNat = cut db (Leaf.spell C D) ∧ Protected (31::kept) x y := by
  obtain ⟨image,tape,other,reference,hr,hl,letter⟩ := data
  obtain ⟨u,hu,pu,cls,fu⟩ := classified_both hw code.init code.compare pc stack.zero
    tape other reference hl
  have gu : Protected kept x u := by intro z hz;apply fu;simp [kept] at hz ⊢;omega
  have im := image.frame gu
  obtain ⟨v,hv,pv,ready,fv⟩ := branchMode_run hw code.branch code.probe code.tail pu
    (fu.stack stack) im.1 im.2.1 im.2.2.1 im.2.2.2.1 hr cls (gu.query tape) letter
  have gv : Protected (30::31::kept) x v := by
    apply fu.join
    intro z hz;apply fv;simp [preserved,kept] at hz ⊢;omega
  obtain ⟨y,hy,py,ptr,fy⟩ := selected_run C code.setup code.pick pv (gv.stack stack) ne
    (im.frame fv.retain) ready (by rw [gv _ (by simp [kept]),hi]) rfl fi letter
  refine ⟨y,((hu.emptyLeft hv).emptyLeft hy).weaken (by unfold dispatchTime;omega),
    py,BitVec.eq_of_toNat_eq ?_,?_,?_⟩
  · rw [ptr,gv _ (by simp)]
  · rw [fy _ (by simp),fv _ (by simp [preserved]),cls.1]
  · intro z hz
    rw [fy _ (by simp [kept] at hz ⊢;omega),gv _ (by simp [kept] at hz ⊢;omega)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def Debris (C : Corpus) (slot cap : ℕ) (m u : Heap w) :=
  ∃ E : Desc, E.length ≤ cap ∧ Leaf.Tape w C (heapRegs u) slot E ∧
    (∀ j ≥ 128, j < slot ∨ slot+4*E.length < j → u j = m j) ∧
    (∀ j, slot ≤ j → j ≤ slot+4*E.length → m j = 0)
theorem Debris.frame {slot cap : ℕ} {m u v : Heap w} (h : Debris C slot cap m u)
    (g : ∀ j ≥ 128, v j = u j) : Debris C slot cap m v := by
  obtain ⟨E,l,t,b,z⟩ := h
  exact ⟨E,l,t.frame (fun j hj => congrArg BitVec.toNat (g j hj)),
    fun j hj out => (g j hj).trans (b j hj out),z⟩
theorem Debris.empty {slot cap : ℕ} {m u : Heap w} (lo : 128 ≤ slot) (fit : slot < 2^(w-1))
    (zero : m slot = 0) (g : ∀ j ≥ 128, u j = m j) : Debris C slot cap m u := by
  refine ⟨[],Nat.zero_le _,⟨lo,fit,?_⟩,fun j hj _ => g j hj,?_⟩
  · unfold heapRegs;rw [g _ lo,zero];rfl
  · intro j hj ht;simp at ht;rw [show j=slot by omega,zero]
theorem Debris.lower {slot cap : ℕ} {m u : Heap w} (h : Debris C slot cap m u)
    (a : ℕ) (lo : 128 ≤ a) (up : a < slot) : u a = m a := by
  obtain ⟨_,_,_,b,_⟩ := h
  exact b a lo (Or.inl up)
theorem clear_back {slot cap : ℕ} {m : Heap w} (hw : Leaf.Small w C)
    (code : placed P b (Leaf.Edit.clearCode b exit)) (pc : x.pc = b)
    (ptr : (x.mem 31).toNat = slot) (h : Debris C slot cap m x.mem) :
    ∃ y, Runs P C x y (24*cap+17) [] ∧ y.pc = exit ∧
      (∀ i ≤ 31, y.mem i = x.mem i) ∧ ∀ i ≥ 128, y.mem i = m i := by
  obtain ⟨E,l,t,bnd,zero⟩ := h
  have tp : Leaf.Tape w C (Leaf.regs x) (Leaf.regs x 31) E := by
    rw [show Leaf.regs x 31 = slot from ptr];exact t
  obtain ⟨y,hy,py,clean⟩ := Leaf.Edit.clear_run hw code pc tp
  have lo := t.bounds.1
  have fp : Leaf.regs x 31 = slot := ptr
  rw [fp] at clean
  refine ⟨y,hy.weaken (fun _ e => e.elim) (by omega),py,?_,?_⟩
  · intro j h
    exact BitVec.eq_of_toNat_eq ((clean j (Or.inl h)).trans (by rw [if_neg (by omega)];rfl))
  · let u := Function.update (heapRegs m) 31 slot
    have uf : u 31 = slot := Function.update_self _ _ _
    have same : ∀ j ≥ 128, u j = (m j).toNat := by
      intro j hj;unfold u;rw [Function.update_of_ne (by omega)];rfl
    rw [← uf] at clean
    have r := Leaf.Edit.Washed.restored (u:=u) (C:=C) (D:=E) clean (by
      rw [uf]
      refine ⟨t,?_⟩
      intro j hj;rw [same j hj.1]
      exact congrArg BitVec.toNat (bnd j hj.1 hj.2)) (by
        rw [uf];intro j l h;rw [same j (by omega),zero j l h];rfl)
    intro j hj
    exact BitVec.eq_of_toNat_eq ((r j hj).trans (same j hj))
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def ScratchMap (addr base sp slot : ℕ) (m : Heap w) :=
  addr+6 < slot ∧ slot < 2^(w-1) ∧
    ∃ ptr, 128 ≤ ptr ∧ ptr+(sp-base) < slot ∧
      (m (addr+6)).toNat = ptr ∧ (m (ptr+(sp-base))).toNat = slot
theorem reset_run {a : Ports} {l : Labels} {addr flag slot cap idx : ℕ} {t : Task w}
    (hw : Leaf.Small w C) (code : Hooks P a l) (pc : y.pc = a.resume)
    (hx : assigned t x 0) (hy : assigned t y idx)
    (stack : Stack y i j p) (hdr : Tagged addr flag x) (pos : 0 < flag)
    (layout : ScratchMap addr i p slot x.mem) (debris : Debris C slot cap x.mem y.mem) :
    ∃ z, Runs P C y z (24*cap+30) [] ∧ z.pc = l.second ∧
      assigned t z idx ∧ (z.mem 30).toNat = flag ∧ (z.mem 31).toNat = slot ∧
      (∀ j ≥ 128, z.mem j = x.mem j) ∧
      (∀ j, j=20 ∨ j=25 ∨ j=26 ∨ j=27 → z.mem j = y.mem j) := by
  obtain ⟨ha,lo,hflag,fit⟩ := hdr
  obtain ⟨top,slotFit,ptr,pLo,pTop,count,address⟩ := layout
  have head : Tagged addr flag y := by
    refine ⟨by rw [hy.2.1,← hx.2.1,ha],lo,?_,fit⟩
    rw [debris.lower _ (by omega) (by omega),hflag]
  obtain ⟨u,hu,pu,mu,fu⟩ := classify_run C code.resume pc stack head
  rw [if_pos pos] at pu
  have size := s4b_pow_half stack.1.2.2.2
  have su := fu.stack stack
  have du := debris.frame (v:=u.mem) (fun z hz => fu z (by right;omega))
  obtain ⟨v,hv,pv,mv,fv⟩ := scratchRead_run C code.scratch pu su
    (addr:=addr) (ptr:=ptr) (target:=slot)
    (by rw [fu _ (by simp [kept]),head.1]) (by omega) (by omega)
    (by rw [du.lower _ (by omega) top,count]) pLo (by omega)
    (by rw [du.lower _ (by omega) pTop,address])
  have dv := du.frame (v:=v.mem) (fun z hz => fv z (by right;omega))
  obtain ⟨z,hz,pz,fz,heap⟩ := clear_back hw code.clear pv mv dv
  have stable : ∀ r, r ∈ kept ∨ r=20 ∨ r=25 ∨ r=26 ∨ r=27 → z.mem r = y.mem r := by
    intro r h
    simp [kept] at h
    rw [fz _ (by omega),fv _ (by simp [kept];omega),fu _ (by simp [kept];omega)]
  refine ⟨z,((hu.emptyLeft hv).emptyLeft hz).weaken (by omega),pz,?_,?_,?_,heap,
    fun r h => stable r (Or.inr h)⟩
  · unfold assigned
    rw [stable 17 (by simp [kept]),stable 18 (by simp [kept]),
      stable 19 (by simp [kept]),stable 21 (by simp [kept])]
    exact hy
  · rw [fz _ (by decide),fv _ (by simp),mu]
  · rw [fz _ (by decide),mv]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def resumeTime (n d e : ℕ) := 24*(d+2)+30 + dispatchTime n d e
structure Routing (C : Corpus) (edit : Bool) (k base limit sp addr flag slot : ℕ)
    (f : Link) (db : List Entry) (D E : Desc) (x : Config w) : Prop where
  small : Leaf.Small w C
  nonempty : db ≠ []
  tagged : Tagged addr flag x
  scratch : ScratchMap addr base sp slot x.mem
  above : limit ≤ slot
  zero : ∀ j, slot ≤ j → j ≤ slot+4*(D.length+2) → x.mem j = 0
  space : Leaf.Edit.Scratch w slot D
  trees : RouteImage edit k db f addr x
  query : Leaf.Edit.Source w C (Leaf.regs x) (Leaf.regs x 17) D slot
  other : Leaf.Edit.Source w C (Leaf.regs x) flag E slot
  reference : Leaf.spell C E = ref db
  refLen : (ref db).length < 2^(w-1)
  patLen : (Leaf.spell C D).length < 2^w
  cutFit : cut db (Leaf.spell C D)+1 < 2^(w-1)
  indexFit : (menu edit k db (Leaf.spell C D)).length < 2^(w-1)
  letterFit : routeKey db (Leaf.spell C D) (mode db (Leaf.spell C D)) < 2^(w-1)
variable {a : Ports} {l : Labels} {edit : Bool} {k addr flag slot idx : ℕ}
variable {db : List Entry} {D E : Desc} {f : Link} {t : Task w}
theorem resume_run (code : Hooks P a l) (pc : y.pc = a.resume)
    (hx : assigned t x 0) (hy : assigned t y idx)
    (sx : Stack x i j p) (sy : Stack y i j p)
    (data : Routing C edit k i j p addr flag slot f db D E x)
    (debris : Debris C slot (D.length+2) x.mem y.mem)
    (hi : idx ≤ (menu edit k db (Leaf.spell C D)).length) :
    ∃ z, Runs P C y z (resumeTime db.length D.length E.length) [] ∧
      Routed edit k db (Leaf.spell C D) f idx l.splice a.done z ∧ assigned t z idx ∧
      Protected [17,18,19] x z ∧ (z.mem 31).toNat = slot ∧ (z.mem 33).toNat = flag ∧
      (z.mem 34).toNat = cut db (Leaf.spell C D) := by
  have flagLo := data.other.1.bounds.1
  obtain ⟨u,hu,pu,au,fp,sp,heap,regs⟩ := reset_run data.small code pc hx hy sy
    data.tagged (by omega) data.scratch debris
  have frame : Protected [17,18,19] x u := by
    intro r h
    rcases h with h|h
    · simp at h;rcases h with rfl|rfl|rfl
      · exact au.1.trans hx.1.symm
      · exact au.2.1.trans hx.2.1.symm
      · exact au.2.2.1.trans hx.2.2.1.symm
    by_cases large : 128 ≤ r
    · exact heap _ large
    rw [regs _ (by omega)]
    have sa := sy.ptr
    have sb := sx.ptr
    have coarse : r=20 ∨ r=25 ∨ r=26 ∨ r=27 := by omega
    rcases coarse with rfl|rfl|rfl|rfl
    · exact BitVec.eq_of_toNat_eq (sa.trans sb.symm)
    · exact BitVec.eq_of_toNat_eq (sy.2.2.2.2.1.trans sx.2.2.2.2.1.symm)
    · exact BitVec.eq_of_toNat_eq (sy.one.trans sx.one.symm)
    · exact sy.zero.trans sx.zero.symm
  have image : RouteImage edit k db f addr u := by
    obtain ⟨na,lo,fit,len,routes⟩ := data.trees
    refine ⟨by rw [frame _ (by simp),na],lo,fit,by rw [heap _ (by omega),len],?_⟩
    intro m hm
    rw [heap _ (by omega)]
    obtain ⟨pos,tree⟩ := routes m hm
    exact ⟨pos,tree.frame frame⟩
  have same : ∀ z ≥ 128, Leaf.regs u z = Leaf.regs x z :=
    fun z hz => congrArg BitVec.toNat (heap z hz)
  have query : Leaf.Tape w C (Leaf.regs u) (Leaf.regs u 17) D := by
    rw [show Leaf.regs u 17 = Leaf.regs x 17 by unfold Leaf.regs;rw [frame _ (by simp)]]
    exact data.query.1.frame same
  have other : Leaf.Tape w C (Leaf.regs u) (Leaf.regs u 30) E := by
    rw [show Leaf.regs u 30 = flag from fp]
    exact data.other.1.frame same
  have live : RouteData edit k db f addr D E C u :=
    ⟨image,query,other,data.reference,data.refLen,data.patLen,data.letterFit⟩
  obtain ⟨z,hz,pz,r33,r34,fz⟩ := dispatch_run data.small code pu (frame.stack sx)
    data.nonempty live au.2.2.2 (hi.trans_lt data.indexFit)
  have stable : Protected kept u z := by intro r h;apply fz;simp [kept] at h ⊢;omega
  refine ⟨z,hu.emptyLeft hz,pz,stable.assigned au,?_,by rw [fz _ (by simp),sp],by rw [r33,fp],r34⟩
  apply frame.join;intro r h;apply fz;simp [kept] at h ⊢;omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- FastDescD9
section
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.GroupRouting
open DynApproxIdx.Main.WeightedGroups
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open DynApproxIdx.Main.StaticErrataOracleIndex.EqualDepth
def Rows (src : ℕ → Word) (edit : Bool) (er : ℕ) (db : List Entry) : Prop :=
  ∀ x ∈ db, ∃ j ≤ er, Reach src edit false j x.2
variable {src : ℕ → Word} {edit : Bool} {er ep spent : ℕ} {db : List Entry} {p : Word}
theorem Rows.content (h : Rows src edit er db) (f : Entry → ℕ) (k : ℕ) :
    Rows src edit er (contentsOf (bins f db) k) := by
  let cmp := fun a b : Entry => decide (f a ≤ f b)
  have hs : (db.mergeSort cmp).Pairwise (fun a b => f a ≤ f b) := by
    have hl := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) db
    simpa only [cmp,decide_eq_true_eq] using hl
  have flat : (bins f db).flatMap Prod.snd = db.mergeSort cmp := (gather_spec f _ hs).1
  intro x hx
  exact h x ((List.mergeSort_perm db cmp).mem_iff.mp (flat ▸ lookup_origin _ k x hx))
theorem Rows.group (h : Rows src edit er db) (f : Entry → ℕ) (is : List Item) :
    Rows src edit er (grouped (bins f db) is) := by
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  exact h.content f i.1 x hi
theorem Rows.trim (h : Rows src edit er db) (d : ℕ) :
    Rows src edit er (dropRows d db) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,a⟩ := h y hy
  exact ⟨j,hj,a.partDrop d⟩
theorem Rows.peeled (h : Rows src edit er db) : Rows src edit er (peel db) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp hx
  obtain ⟨j,hj,a⟩ := h y hy
  obtain ⟨i,w⟩ := y
  cases w with
  | nil => simp at he
  | cons b w =>
    have e : (i,w) = x := by simpa using he
    subst x
    exact ⟨j,hj,a.partDrop 1⟩
theorem Rows.reference (h : Rows src edit er db) (hn : db ≠ []) :
    ∃ j ≤ er, Reach src edit false j (ref db) := by
  obtain ⟨v,hv,hp⟩ := MajorityReference.heavy_prefix (keys:=db.map Prod.snd) (by simpa using hn)
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hv
  obtain ⟨j,hj,a⟩ := h x hx
  have eq : x.2.take (ref db).length = ref db := by
    rw [he]
    obtain ⟨z,hz⟩ := hp
    rw [← hz]
    exact List.take_left
  exact ⟨j,hj,eq ▸ a.partTake (ref db).length⟩
theorem Rows.expanded (h : Rows src edit er db) {r : Word} {j : ℕ}
    (a : Reach src edit false j r) : Rows src edit (er+1) (expand edit r db) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := List.mem_flatMap.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,hk,b⟩ := h y hy
  exact ⟨k+1,Nat.succ_le_succ hk,Reach.correction a b hv⟩
end DynApproxIdx.Main.DescLCE.FastLift
end

-- LeafGrowth
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
open Dispatch Fast ErrataBuckets WeightedGroups GroupRouting MajorityReference NextLetter EqualDepth
namespace Growth
variable {edit : Bool} {k ep er K : ℕ} {db : List Entry} {pat : Word} {τ : Ticket}
variable {src : ℕ → Word} {R : Desc}
def dp (t : Ticket) := if t.op < 3 then 0 else 1
def dr (t : Ticket) := if t.op = 0 then 1 else 0
def Law (edit : Bool) (k : ℕ) (db : List Entry) (t : Ticket) :=
  t.op ≤ 5 ∧ t.k + dp t + dr t ≤ k+1 ∧
  ∀ {src : ℕ → Word} {er : ℕ}, FastLift.Rows src edit er db → FastLift.Rows src edit (er + dr t) t.rows
theorem prior_law {g : Route} (hn : db ≠ []) (h : τ ∈ prior edit k db g) : Law edit k db τ := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  refine ⟨by simp,by simp [dp,dr],?_⟩
  intro src er hr
  obtain ⟨j,_,a⟩ := hr.reference hn
  exact (hr.group (Fast.off db) (members t)).expanded a
theorem later_law {g : Route} (h : τ ∈ later edit k db g) : Law edit k db τ := by
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
  cases edit <;> simp at ht
  · subst τ
    exact ⟨by simp,by simp [dp,dr],fun hr => hr.group (Fast.off db) (members t)⟩
  · rcases ht with rfl|rfl|rfl <;>
      exact ⟨by simp,by simp [dp,dr],fun hr => hr.group (Fast.off db) (members t)⟩
theorem outer_law {g : Route} {a b : Bool} (hn : db ≠ []) (h : τ ∈ outerMenu edit k db g a b) :
    Law edit k db τ := by
  rcases List.mem_append.mp h with hm|hm
  · exact prior_law hn hm
  split at hm
  · simp at hm;subst τ
    exact ⟨by simp,by simp [dp,dr],fun _ _ h => by cases h⟩
  split at hm
  · simp at hm
  rcases List.mem_append.mp hm with hl|ht
  · exact later_law hl
  simp at ht;subst τ
  refine ⟨by simp,by simp [dp,dr],?_⟩
  intro src er hr
  simp only [dr,tieRows]
  cases g.equal with
  | none => intro _ h;cases h
  | some i => exact (hr.content (Fast.off db) i.1).trim _
theorem term_rows (hr : FastLift.Rows src edit er db) :
    FastLift.Rows src edit er (terminalRows db) :=
  (hr.content (Fast.off db) (ref db).length).trim _
theorem inner_law {zs : List Piece} (h : τ ∈ innerSide edit k (bins NextLetter.tag (terminalRows db)) zs) :
    Law edit k db τ := by
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
  cases edit <;> simp at ht
  · subst τ
    exact ⟨by simp,by simp [dp,dr],fun hr => ((term_rows hr).group NextLetter.tag (members t)).peeled⟩
  · rcases ht with rfl|rfl|rfl
    · exact ⟨by simp,by simp [dp,dr],fun hr => (term_rows hr).group NextLetter.tag (members t)⟩
    all_goals exact ⟨by simp,by simp [dp,dr],fun hr => ((term_rows hr).group NextLetter.tag (members t)).peeled⟩
theorem menu_law (h : τ ∈ menu edit k db pat) : Law edit k db τ := by
  unfold menu at h
  split at h
  · simp at h
  rename_i hn
  rcases List.mem_append.mp h with ho|hi
  · exact outer_law hn ho
  split at hi
  · rcases List.mem_append.mp hi with hs|he
    · rcases List.mem_append.mp hs with hl|hu
      · exact inner_law hl
      · exact inner_law hu
    simp at he;subst τ
    refine ⟨by simp,by simp [dp,dr],?_⟩
    intro src er hr
    exact ((term_rows hr).group NextLetter.tag _).peeled
  simp at hi
theorem menu_op (h : τ ∈ menu edit k db pat) : τ.op ≤ 5 := (menu_law h).1
end Growth
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- DispatchFinal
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
variable {a : Ports} {l : Labels} {edit : Bool} {k addr flag slot idx : ℕ}
variable {db : List Entry} {D E : Desc} {f : Link} {t : Task w}
def Linked (f : Link) (τ : Ticket) (slot : ℕ) (t : Task w) :=
  t.pattern.toNat = slot ∧ t.table.toNat = (f τ).1 ∧ t.offset.toNat = (f τ).2
theorem prepare_child (code : Hooks P a l) (pc : y.pc = l.splice)
    (hx : Stack x i j p) (hy : assigned t y idx) (fy : Protected [17,18,19] x y)
    (data : Routing C edit k i j p addr flag slot f db D E x)
    (hslot : (y.mem 31).toNat = slot) (hflag : (y.mem 33).toNat = flag)
    (hcut : (y.mem 34).toNat = cut db (Leaf.spell C D))
    {τ : Ticket} (mem : τ ∈ menu edit k db (Leaf.spell C D)) (pick : Picked f τ y) :
    ∃ z c, Runs P C y z (Leaf.Edit.Time D E) [] ∧ z.pc = a.push ∧
      assigned t z idx ∧ Stack z i j p ∧ incoming c z ∧ Linked f τ slot c ∧
      Debris C slot (D.length+2) x.mem z.mem ∧
      ∃ F, Leaf.Tape w C (Leaf.regs z) slot F ∧ F.length ≤ D.length+2 ∧
        Leaf.spell C F = (Ticket.read (ref db) (Leaf.spell C D) τ).2.1 := by
  have same : ∀ z ≥ 128, Leaf.regs y z = Leaf.regs x z :=
    fun z hz => congrArg BitVec.toNat (fy z (by right;omega))
  have h31 : Leaf.regs y 31 = slot := hslot
  have source : Leaf.Edit.Source w C (Leaf.regs y) (Leaf.regs y 17) D (Leaf.regs y 31) := by
    rw [h31,show Leaf.regs y 17 = Leaf.regs x 17 by unfold Leaf.regs;rw [fy _ (by simp)]]
    exact ⟨data.query.1.frame same,data.query.2⟩
  have other : Leaf.Edit.Source w C (Leaf.regs y) (Leaf.regs y 33) E (Leaf.regs y 31) := by
    rw [h31,show Leaf.regs y 33 = flag from hflag]
    exact ⟨data.other.1.frame same,data.other.2⟩
  obtain ⟨z,hz,pz,inc,keep,F,installed,spelled,size⟩ := Leaf.Edit.ticket_run data.small
    code.splice pc pick (Leaf.Growth.menu_op mem) hcut data.cutFit source other rfl data.reference
    (by rw [h31];exact data.space)
  obtain ⟨_,tape,outside⟩ := installed
  rw [h31] at tape outside
  have debris : Debris C slot (D.length+2) x.mem z.mem := by
    refine ⟨F,size,tape,?_,fun d hl hu => data.zero d hl (by omega)⟩
    intro d hd g
    exact (BitVec.eq_of_toNat_eq (outside d ⟨hd,g⟩)).trans (fy d (by right;omega))
  refine ⟨z,_,hz,pz,?_,?_,inc,⟨hslot,pick.2.1,pick.2.2⟩,debris,F,tape,size,spelled⟩
  · unfold assigned
    rw [keep 17 (by simp [Leaf.Edit.Protect]),keep 18 (by simp [Leaf.Edit.Protect]),keep 19 (by simp [Leaf.Edit.Protect]),keep 21 (by simp [Leaf.Edit.Protect])]
    exact hy
  · obtain ⟨hl,hb,hp,h20,h25,h26,h27,_⟩ := fy.stack hx
    refine ⟨hl,hb,hp,by rw [keep 20 (by simp [Leaf.Edit.Protect]),h20],by rw [keep 25 (by simp [Leaf.Edit.Protect]),h25],
      by rw [keep 26 (by simp [Leaf.Edit.Protect]),h26],by rw [keep 27 (by simp [Leaf.Edit.Protect]),h27],?_⟩
    intro r low hi
    rw [debris.lower r (hx.lo.trans low) (hi.trans_le data.above)]
    exact hx.2.2.2.2.2.2.2 r low hi
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
abbrev Booking (w : ℕ) := Request → Task w → ℕ → Heap w → ℕ × ℕ
def checkpoint (C : Corpus) (book : Booking w) (r : Request) (t : Task w) (sp idx : ℕ)
    (m u : Heap w) :=
  if idx = 0 then ∀ i ≥ 128, u i = m i
  else Debris C (book r t sp m).1 (book r t sp m).2 m u
def checked (d : Driver w) (book : Booking w) :=
  {d with cursor := checkpoint d.C book}
def Positioned (C : Corpus) (slot sp cap : ℕ) (r : Request) (m u : Heap w) :=
  (∃ F : Desc, Leaf.Tape w C (heapRegs u) slot F ∧ F.length ≤ cap ∧ Leaf.spell C F = r.2.1) ∧
  ∀ j ≥ 128, (j < sp ∨ sp+4 ≤ j) → (j < slot ∨ slot+4*cap < j) → u j = m j
def Adjacent (d : Driver w) (sp slot k : ℕ) (f : Link) (db : List Entry)
    (D : Desc) (m : Heap w) :=
  ∀ τ ∈ menu d.edit k db (Leaf.spell d.C D), ∀ c : Task w, Linked f τ slot c →
    ∀ u : Heap w, Positioned d.C slot sp (D.length+2)
      (Ticket.read (ref db) (Leaf.spell d.C D) τ) m u →
      d.resident (Ticket.read (ref db) (Leaf.spell d.C D) τ) c (sp+4) u
def NodeImage (d : Driver w) (book : Booking w) (r : Request) (t : Task w) (sp : ℕ) (x : Config w) :=
  EntryImage w d.C d.tabs d.cost r.1 r.2.1 r.2.2 x ∧
  (((r.1 = 0 ∨ r.2.2 = []) ∧ ∃ addr, Tagged addr 0 x ∧ 5 ≤ d.cost) ∨
   ∃ k db D E addr flag slot f, r = (k+1,Leaf.spell d.C D,db) ∧
    book r t sp x.mem = (slot,D.length+2) ∧
    Routing d.C d.edit k d.base d.limit sp addr flag slot f db D E x ∧
    resumeTime db.length D.length E.length + Leaf.Edit.Time D E ≤ d.cost ∧
    Adjacent d sp slot k f db D x.mem)
def Coherent (d : Driver w) (book : Booking w) :=
  ∀ {r t sp x}, assigned t x 0 → Stack x d.base d.limit sp →
    d.resident r t sp x.mem → sp + 8*rank r ≤ d.limit → NodeImage d book r t sp x
theorem Routed.end_at {edit : Bool} {k idx done : ℕ} {db : List Entry} {pat : Word} {f : Link}
    (h : Routed edit k db pat f idx exit done x)
    (eq : (siblings edit (k+1,pat,db)).length = idx) : x.pc = done := by
  have len := (menu_limit (edit := edit) (k := k) (db := db) (pat := pat)).trans eq
  rw [Routed,Chosen,List.getElem?_eq_none len.le] at h
  exact h.1
theorem Routed.at_child {edit : Bool} {k idx done : ℕ} {db : List Entry} {pat : Word} {f : Link}
    {τ : Ticket} (h : Routed edit k db pat f idx exit done x)
    (eq : (menu edit k db pat)[idx]? = some τ) : x.pc = exit ∧ Picked f τ x := by
  rw [Routed,Chosen,eq] at h
  exact h
theorem checkpoint.stale {d : Driver w} {book : Booking w}
    {t : Task w} {r : Request} {sp idx slot cap : ℕ}
    (h : checkpoint d.C book r t sp idx x.mem y.mem)
    (eq : book r t sp x.mem = (slot,cap)) (lo : 128 ≤ slot)
    (fit : slot < 2^(w-1)) (zero : x.mem slot = 0) :
    Debris d.C slot cap x.mem y.mem := by
  rw [checkpoint,eq] at h
  split at h
  · exact Debris.empty lo fit zero h
  · exact h
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
theorem positioned_of_launch {d : Driver w} {sp slot cap : ℕ}
    {r : Request} {c : Task w} (above : d.limit ≤ slot)
    (dirty : Debris d.C slot cap x.mem y.mem)
    (tape : ∃ F : Desc, Leaf.Tape w d.C (Leaf.regs y) slot F ∧ F.length ≤ cap ∧
      Leaf.spell d.C F = r.2.1)
    (launch : Launched d.a d.base d.limit sp c y z) :
    Positioned d.C slot sp cap r x.mem z.mem := by
  obtain ⟨F,tf,size,spell⟩ := tape
  obtain ⟨E,hE,_,bound,_⟩ := dirty
  have top := launch.2.2.1.2.2.1
  refine ⟨⟨F,?_,size,spell⟩,?_⟩
  · have transfer : ∀ (A : Desc) (b : ℕ), slot ≤ b → Leaf.Tape w d.C (Leaf.regs y) b A →
        Leaf.Tape w d.C (heapRegs z.mem) b A := by
      intro A
      induction A with
      | nil =>
        intro b hb ht
        refine ⟨ht.1,ht.2.1,?_⟩
        exact (congrArg BitVec.toNat (launch.2.2.2 b ht.1 (by omega))).trans ht.2.2
      | cons a A ih =>
        intro b hb ht
        obtain ⟨lo,h0,h1,h2,h3,good,tail⟩ := ht
        have cell : ∀ j ≥ b, heapRegs z.mem j = Leaf.regs y j :=
          fun j hj => congrArg BitVec.toNat (launch.2.2.2 j (by omega) (by omega))
        exact ⟨lo,(cell _ le_rfl).trans h0,(cell _ (by omega)).trans h1,
          (cell _ (by omega)).trans h2,(cell _ (by omega)).trans h3,good,ih _ (by omega) tail⟩
    exact transfer F slot le_rfl tf
  · intro j hj hsp hs
    exact (launch.2.2.2 j hj hsp).trans (bound j hj (by omega))
theorem follow {d : Driver w} {book : Booking w} {l : Labels}
    (code : Hooks d.P d.a l) (valid : Coherent d book)
    {r : Request} {t : Task w} {sp idx : ℕ} {s : Request}
    (pre post : List Request) (pending : Pending (checked d book) r t sp idx x y)
    (active : Active (checked d book) r t sp x)
    (room : sp+8*rank r ≤ d.limit) (partition : siblings d.edit r = pre ++ s :: post)
    (index : pre.length = idx) :
    ∃ u c, Runs d.P d.C y u d.cost [] ∧ u.pc = d.a.push ∧ assigned t u idx ∧
      Stack u d.base d.limit sp ∧ incoming c u ∧
      (∀ v, Launched d.a d.base d.limit sp c u v → d.resident s c (sp+4) v.mem) ∧
      (∀ z, Protected [17,18,19] u z → checkpoint d.C book r t sp (idx+1) x.mem z.mem) := by
  obtain ⟨_,hx,sx,localData⟩ := active
  obtain ⟨pc,hy,sy,cursor⟩ := pending
  obtain ⟨_,h⟩ := valid hx sx localData room
  rcases h with ⟨h,_⟩|⟨k,db,D,E,addr,flag,slot,f,rfl,eq,data,cost,adjacent⟩
  · rcases r with ⟨k,p,db⟩
    rcases h with h|h
    · change k=0 at h
      simp [h,siblings] at partition
    · change db=[] at h
      cases k <;> simp [h,siblings] at partition
  have dirty := checkpoint.stale (d:=d) (book:=book) (idx:=idx) (x:=x) (y:=y)
    cursor eq data.space.1 data.scratch.2.1 (data.zero _ le_rfl (by omega))
  obtain ⟨τ,hτ,read⟩ := menu_head partition
  rw [index] at hτ
  have mem := List.mem_of_getElem? hτ
  obtain ⟨v,hv,hv',av,fv,s31,s33,s34⟩ := resume_run code pc hx hy sx sy data dirty
    (List.getElem?_eq_some_iff.mp hτ).choose.le
  obtain ⟨pv,pick⟩ := Routed.at_child hv' hτ
  obtain ⟨u,c,hu,pu,au,su,cu,link,debris,child⟩ :=
    prepare_child code pv sx av fv data s31 s33 s34 mem pick
  refine ⟨u,c,(hv.emptyLeft hu).weaken cost,pu,au,su,cu,?_,?_⟩
  · intro z launch
    rw [← read]
    exact adjacent τ mem c link _ (positioned_of_launch (d:=d) data.above debris child launch)
  · intro z frame
    rw [checkpoint,eq,if_neg (by omega)]
    exact debris.frame (fun j hj => frame j (by right;omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
def remember (d : Driver w) (book : Booking w) :=
  {d with cursor := fun r t sp idx m u =>
    (∃ initial : Config w, Active d r t sp initial ∧ initial.mem = m) ∧
    checkpoint d.C book r t sp idx m u}
theorem finish_node {d : Driver w} {book : Booking w} {l : Labels}
    (code : Hooks d.P d.a l) (valid : Coherent d book)
    {r : Request} {t : Task w} {sp idx : ℕ}
    (active : Active (remember d book) r t sp x)
    (pending : Pending (remember d book) r t sp idx x y)
    (room : sp+8*rank r ≤ d.limit) (last : (siblings d.edit r).length = idx) :
    ∃ u, Runs d.P d.C y u d.cost [] ∧ u.pc = d.a.done ∧ Protected [] x u := by
  obtain ⟨_,hx,sx,localData⟩ := active
  obtain ⟨pc,hy,sy,_,cursor⟩ := pending
  obtain ⟨_,h⟩ := valid hx sx localData room
  rcases h with ⟨h,addr,tag,fit⟩|⟨k,db,D,E,addr,flag,slot,f,rfl,eq,data,cost,_⟩
  · have index : idx = 0 := by
      rw [← last]
      rcases r with ⟨k,p,db⟩
      rcases h with h|h
      · change k=0 at h;simp [h,siblings]
      · change db=[] at h;cases k <;> simp [h,siblings]
    rw [index,checkpoint,if_pos rfl] at cursor
    obtain ⟨head,lo,ptr,small⟩ := tag
    have headY : Tagged addr 0 y := by
      exact ⟨by rw [hy.2.1,← hx.2.1,head],lo,by rw [cursor _ (by omega),ptr],small⟩
    obtain ⟨u,hu,pu,_,fu⟩ := classify_run d.C code.resume pc sy headY
    rw [if_neg (by decide)] at pu
    refine ⟨u,hu.weaken fit,pu,?_⟩
    intro z hz
    rw [fu _ (hz.imp_left (by simp))]
    by_cases large : 128 ≤ z
    · exact cursor z large
    have hsmall : z=20 ∨ z=25 ∨ z=26 ∨ z=27 := by simp at hz;omega
    rcases hsmall with rfl|rfl|rfl|rfl
    · exact BitVec.eq_of_toNat_eq (sy.ptr.trans sx.ptr.symm)
    · exact BitVec.eq_of_toNat_eq (sy.2.2.2.2.1.trans sx.2.2.2.2.1.symm)
    · exact BitVec.eq_of_toNat_eq (sy.one.trans sx.one.symm)
    · exact sy.zero.trans sx.zero.symm
  · have dirty := checkpoint.stale (d:=d) (book:=book) (idx:=idx) (x:=x) (y:=y)
      cursor eq data.space.1 data.scratch.2.1 (data.zero _ le_rfl (by omega))
    obtain ⟨v,hv,hv',_,fv,_⟩ := resume_run code pc hx hy sx sy data dirty
      (by rw [menu_limit,last])
    exact ⟨v,hv.weaken (by omega),Routed.end_at hv' last,fv.weaken⟩
theorem local_code {d : Driver w} {book : Booking w} {l : Labels}
    (code : Hooks d.P d.a l) (control : Installed d.P d.a) (valid : Coherent d book) :
    LocalCode (remember d book) := by
  refine ⟨control,?_,?_,?_⟩
  · intro r t sp x hx room
    have image := valid hx.2.1 hx.2.2.1 hx.2.2.2 room
    obtain ⟨y,hy,py,fy⟩ := entry_run d.edit code.start hx.1 hx.2.2.1 image.1
    exact ⟨y,hy,py,fy.assigned hx.2.1,fy.stack hx.2.2.1,⟨x,hx,rfl⟩,
      by rw [checkpoint,if_pos rfl];exact fun i hi => fy i (by right;omega)⟩
  · intro r t sp i x y s pre post pending room part index
    obtain ⟨pc,ay,sy,⟨initial,act,mem⟩,check⟩ := pending
    rw [← mem] at check
    have step : Pending (checked d book) r t sp i initial y := ⟨pc,ay,sy,check⟩
    obtain ⟨u,c,hu,pu,au,su,cu,launch,ret⟩ :=
      follow code valid pre post step act room part index
    exact ⟨u,c,hu,pu,au,su,cu,launch,fun z hz => ⟨⟨initial,act,mem⟩,by rw [← mem];exact ret z hz⟩⟩
  · intro r t sp i x y act pend room last
    exact finish_node code valid act pend room last
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- CoherentLink
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Dispatch (Task Booking Coherent absolute)
open Build (raw)
abbrev Resides (w : ℕ) :=
  Dispatch.Request → Task w → ℕ → (ℕ → BitVec w) → Prop
def dataOnly {w : ℕ} (holds : Resides w) : Relations w :=
  ⟨holds,fun _ _ _ _ _ _ => False⟩
def RootLayout (body : OracleProgram) (d s e : ℕ) (I : Image) : Prop :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ ready : Config w, I N a k edit C db ready →
    ∀ h < C.size, ∀ m p, Meta ready m p →
    ∀ x : Config w, Root C h ready x m p →
    Dispatch.Stack x (p+5) (limit p N) (p+5) → Dispatch.assigned (rootTask w p m) x 0 →
    Leaf.Tape w C (Leaf.regs x) p (raw C h) →
    ∃ (holds : Resides w) (book : Booking w),
      holds (k,wordAt C h,entries C db) (rootTask w p m) (p+5) x.mem ∧
      Coherent (frame (assembledCode body) (absolute (visitPC body)) N k p s e
        edit C db (dataOnly holds)) book
theorem of_layout (body : OracleProgram) (d b s e : ℕ) (I : Image)
    (hd : 20 ≤ d)
    (make : Indexing (assembledCode body) (40+body.length) d b e I)
    (layout : RootLayout body d s e I) :
    LayerProgram (assembledCode body) 105 (factor (b+26+8+18) (3*s+30+41) e) e d := by
  apply concrete_layer body d b s e I hd make
  intro code N a k edit C db hn hk hv w hw ready image h hh m p metaOk x _ root stack task pat
  obtain ⟨holds,book,resident,valid⟩ :=
    layout N a k edit C db hn hk hv w hw ready image h hh m p metaOk x root stack task pat
  let runner := frame (assembledCode body) (absolute (visitPC body)) N k p s e edit C db
    (dataOnly holds)
  let rels : Relations w := ⟨holds,(Dispatch.remember runner book).cursor⟩
  refine ⟨rels,resident,?_⟩
  intro installed
  exact Dispatch.local_code (d:=runner) code installed valid
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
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

-- Slots
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open ErrataCosts (Desc)
variable {w K base limit sp addr : ℕ} {x y : Config w} {m z : Heap w}
def slot (K base limit sp : ℕ) := limit + slotCount base limit + slotSize K * (sp-base)
def SlotMap (K base limit : ℕ) (m : Heap w) :=
  128 ≤ base ∧ base ≤ limit ∧ slotEnd K base limit < 2^(w-1) ∧
  ∀ sp, base ≤ sp → sp ≤ limit → (m (limit+(sp-base))).toNat = slot K base limit sp
def Available (K base limit sp : ℕ) (m : Heap w) :=
  ∀ i, slot K base limit sp ≤ i → i < slotEnd K base limit → m i = 0
theorem slot_next {u v : ℕ} (hlo : base ≤ u) (h : u < v) :
    slot K base limit u + slotSize K ≤ slot K base limit v := by
  have h1 : u-base+1 ≤ v-base := by omega
  have := Nat.mul_le_mul_left (slotSize K) h1
  rw [Nat.mul_succ] at this; unfold slot;omega
theorem slot_end (hi : sp ≤ limit) : slot K base limit sp + slotSize K ≤ slotEnd K base limit := by
  have h : sp-base+1 ≤ slotCount base limit := by unfold slotCount;omega
  have := Nat.mul_le_mul_left (slotSize K) h
  rw [Nat.mul_succ] at this; unfold slot slotEnd;omega
theorem SlotMap.scratch (map : SlotMap K base limit m)
    (lo : base ≤ sp) (hi : sp ≤ limit) (addrFit : addr+6 < limit)
    (header : (m (addr+6)).toNat = limit) :
    ScratchMap addr base sp (slot K base limit sp) m := by
  obtain ⟨low,cap,room,pointer⟩ := map
  have last := slot_end (K:=K) (base:=base) hi
  refine ⟨?_,by omega,limit,by omega,?_,header,pointer sp lo hi⟩ <;>
    unfold slot slotCount <;> omega
theorem SlotMap.frame (map : SlotMap K base limit m)
    (keep : ∀ i, limit ≤ i → i < limit + slotCount base limit → z i = m i) :
    SlotMap K base limit z := by
  refine ⟨map.1,map.2.1,map.2.2.1,?_⟩
  intro u lo hi
  rw [keep _ (by omega) (by unfold slotCount;omega),map.2.2.2 u lo hi]
theorem SlotMap.room (map : SlotMap K base limit m) (hi : sp ≤ limit)
    {D : Desc} (short : D.length ≤ 2*K+1) :
    Leaf.Edit.Scratch w (slot K base limit sp) D := by
  have low := map.1
  have later := map.2.1
  have bound := map.2.2.1
  have last := slot_end (K:=K) (base:=base) hi
  unfold slotSize at last
  constructor
  · unfold slot;omega
  · omega
theorem Available.zeroes (clean : Available K base limit sp m)
    (hi : sp ≤ limit) {D : Desc} (short : D.length ≤ 2*K+1) :
    ∀ i, slot K base limit sp ≤ i → i ≤ slot K base limit sp+4*(D.length+2) → m i = 0 := by
  have last := slot_end (K:=K) (base:=base) hi
  unfold slotSize at last
  exact fun i low high => clean i low (by omega)
theorem Available.pass (clean : Available K base limit sp m) (lo : base ≤ sp)
    (keep : ∀ i, slot K base limit sp + slotSize K ≤ i → i < slotEnd K base limit → z i = m i) :
    Available K base limit (sp+4) z := by
  intro i low high
  have next := slot_next (K:=K) (limit:=limit) lo (show sp < sp+4 by omega)
  rw [keep i (by omega) high,clean i (by omega) high]
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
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

-- High
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open StaticErrataOracleIndex.Build (base raw)
open Dispatch
variable {w N k p m : ℕ} {x y ready : Config w}
def Agrees (p : ℕ) (x y : Config w) :=
  ∀ j, base w ≤ j → j < p → y.mem j = x.mem j
def Slots (N k p : ℕ) (x : Config w) :=
  SlotMap k (p+5) (limit p N) x.mem ∧ Available k (p+5) (limit p N) (p+5) x.mem
theorem Slots.frame (h : Slots N k p x)
    (keep : ∀ j ≥ limit p N, y.mem j = x.mem j) : Slots N k p y := by
  refine ⟨h.1.frame (fun i hi _ => keep i hi),?_⟩
  intro i lo hi
  have pos : limit p N ≤ i := by unfold slot at lo; omega
  rw [keep i pos,h.2 i lo hi]
abbrev Data := (N a k : ℕ) → Bool → Corpus → Dictionary → (m p : ℕ) →
  {w : ℕ} → Config w → Prop
def stored (D : Data) : Image :=
  fun N a k edit C db {_} ready =>
    ∃ m p z, Meta ready m p ∧ D N a k edit C db m p z ∧
      Agrees p z ready ∧ Slots N (4*(Nat.log 2 N+1)) p ready
theorem stored_of_data {D : Data} {a : ℕ} {edit : Bool} {C : Corpus} {db : Dictionary}
    (data : D N a k edit C db m p x) (slots : Slots N (4*(Nat.log 2 N+1)) p x)
    (header : Meta ready m p) (low : 131+imageSize edit k C db ≤ base w)
    (separate : 131+imageSize edit k C db ≤ p)
    (keep : ∀ j ≥ 131+imageSize edit k C db, ready.mem j=x.mem j) :
    stored D N a k edit C db ready := by
  refine ⟨m,p,x,header,data,fun i hi _ => keep i (by omega),slots.frame ?_⟩
  intro i hi
  unfold limit at hi
  exact keep i (by omega)
theorem stored.root {D : Data} {a h : ℕ} {edit : Bool} {C : Corpus} {db : Dictionary}
    (data : stored D N a k edit C db ready)
    (header : Meta ready m p) (start : Root C h ready y m p)
    (hi : 128 ≤ base w) :
    (∃ z, D N a k edit C db m p z ∧ Agrees p z y) ∧ Slots N (4*(Nat.log 2 N+1)) p y := by
  obtain ⟨m',p',z,other,d,keep,slots⟩ := data
  have em : m' = m := other.1.symm.trans header.1
  have ep : p' = p := other.2.1.symm.trans header.2.1
  subst m' p'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ret⟩ := start
  refine ⟨⟨z,d,?_⟩,slots.frame ?_⟩
  · exact fun i lo top => (ret i (by omega) (.inl top)).trans (keep i lo top)
  · intro i lo
    have hp := slots.1.1
    unfold limit at lo
    exact ret i (by omega) (.inr (by omega))
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- LeafCosts
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
open Dispatch Fast ErrataBuckets WeightedGroups GroupRouting MajorityReference NextLetter EqualDepth
namespace Growth
variable {edit : Bool} {k ep er K : ℕ} {db : List Entry} {pat : Word} {τ : Ticket}
variable {R : Desc} {f : Link} {P : OracleProgram} {b push : ℕ} {u : Config w}
def localTime (K : ℕ) := 1024*(K+1)
end Growth
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- LeafCostLocal
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config Instr)
open Native RankRAM ErrataDivergence ErrataCosts DescLCE
variable {w i j p q r : ℕ} {C : Corpus} {m z : Mem} {s t : Seg} {D E : Desc}
open Fast
namespace Growth
variable {K h n d : ℕ}
theorem leaf_local (hd : d ≤ 2*K+1) (hr : h ≤ 2*K+1) :
    leafBudget d h n + 14 ≤ localTime K * depth n := by
  unfold leafBudget searchBudget depth rate localTime
  have h1 : 2*(96*(d+h)+106) + 49 ≤ 1024*(K+1) := by omega
  have h2 := Nat.mul_le_mul_right (Nat.log 2 n+1) h1
  nlinarith
theorem internal_local (hd : D.length ≤ 2*K+1) (hr : E.length ≤ 2*K+1) (n : ℕ) :
    max (96*(D.length+E.length)+9*depth n+124 + 5)
      (24*(D.length+2)+30 + (96*(D.length+E.length)+30*D.length+9*depth n+158) +
        Edit.Time D E) ≤ localTime K * depth n := by
  unfold localTime Edit.Time depth
  rw [Nat.mul_add (1024*(K+1)) (Nat.log 2 n) 1,Nat.mul_one]
  have h : 1024 * Nat.log 2 n ≤ 1024 * (K+1) * Nat.log 2 n :=
    Nat.mul_le_mul_right _ (by omega)
  omega
end Growth
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
end

-- DispatchArena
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
def intact (A : Arena w) (m : Heap w) :=
  ∀ i, 128 ≤ i → i < A.base → m i = A.cells i
structure ValidArena (A : Arena w) : Prop where
  small : Leaf.Small w A.C
  bound : A.tabs.flatten.length < 2^(w-1)
  wide : 14*A.K+1 < 2^(w-1)
  nodes : ∀ k db addr off, A.present k db addr off →
    129 ≤ addr ∧ addr < A.base ∧
    ∀ m, intact A m →
    match k with
    | 0 => flatRecord A m db addr off
    | k+1 => if db = [] then flatRecord A m db addr off else innerRecord A m k db addr off
def inFlight (A : Arena w) (r : Request) (t : Task w) (sp : ℕ) (m : Heap w) (D : Desc) :=
  A.present r.1 r.2.2 t.table.toNat t.offset.toNat ∧ intact A m ∧
  SlotMap A.K A.base A.limit m ∧ Available A.K A.base A.limit sp m ∧
  Leaf.Edit.Source w A.C (heapRegs m) t.pattern.toNat D (slot A.K A.base A.limit sp) ∧
  Leaf.spell A.C D = r.2.1 ∧ (∀ a ∈ r.2.1, a+1 < 2^(w-1)) ∧
  r.2.1.length + rank r < 2^(w-1) ∧ D.length + 2*rank r ≤ 2*A.K+1
def inUse (A : Arena w) (r : Request) (t : Task w) (sp : ℕ) (m : Heap w) :=
  ∃ D, inFlight A r t sp m D
open Classical in
noncomputable def allocation (A : Arena w) : Booking w :=
  fun r t sp m =>
    let count := if h : ∃ D, inFlight A r t sp m D then h.choose.length else 0
    (slot A.K A.base A.limit sp,count+2)
def driverFor (P : OracleProgram) (b : ℕ) (A : Arena w) :=
  Driver.mk P A.C (absolute b) A.base A.limit (Leaf.Growth.localTime A.K * (A.K+1))
    A.tabs A.edit (inUse A) (fun _ _ _ _ _ _ => False)
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- RootArena
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open StaticErrataOracleIndex.Build (base raw fit capacity quarters)
open Dispatch Native Fast
variable {w N a k p m h : ℕ} {x y ready : Config w}
  {C : Corpus} {db : Dictionary} {edit : Bool}
def records : Data := fun N _ k edit C db m p {_} z =>
  ∃ dir : Directory, dir k (entries C db) m 0 ∧
    ∀ y, Agrees p z y → ValidArena (rootArena N k p edit C db y dir)
theorem arena_cost {e : ℕ} (he : 2 ≤ e) :
    (volume N+1)*Leaf.Growth.localTime (volume N) ≤ 25600*(Nat.log 2 N+1)^e := by
  apply le_trans _ (Nat.mul_le_mul_left 25600
    (Nat.pow_le_pow_right (by omega : 0 < Nat.log 2 N+1) he))
  unfold Leaf.Growth.localTime volume
  nlinarith
theorem root_in_use (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db)
    (hw : 5*Nat.clog 2 (N+a+3) ≤ w)
    (data : stored records N a k edit C db ready)
    (hh : h < C.size) (header : Meta ready m p) (start : Root C h ready x m p)
    (task : assigned (rootTask w p m) x 0) (tape : Leaf.Tape w C (Leaf.regs x) p (raw C h)) :
    ∃ dir : Directory, let A := rootArena N k p edit C db x dir
      ValidArena A ∧ inUse A (k,wordAt C h,entries C db) (rootTask w p m) (p+5) x.mem := by
  have cap := capacity hn hw
  have half := (quarters (fit hn hw).1).2
  obtain ⟨⟨z,⟨dir,present,valid⟩,kept⟩,slots⟩ := stored.root data header start (by omega)
  have eqp : (rootTask w p m).pattern.toNat = p := task.1 ▸ start.1
  have eqm : (rootTask w p m).table.toNat = m := task.2.1 ▸ start.2.1
  have bound : rank (k,wordAt C h,entries C db) ≤ volume N :=
    rank_cap k N _ _ (by simpa [entries] using hv.2.2.2.1) hk
  have len := wordAt_length_le hv h
  have ln := Nat.log_le_self 2 N
  have size : (raw C h).length = 1 := rfl
  refine ⟨dir,valid x kept,raw C h,?_,fun _ _ _ => rfl,slots.1,slots.2,?_,?_,?_,?_,?_⟩
  · rw [eqm]; exact present
  · rw [eqp]; exact ⟨tape,by unfold slot; simp only [rootArena,limit]; omega⟩
  · simp [rootArena,Leaf.spell,raw,ErrataCosts.Desc.word,ErrataCosts.Seg.word]
  · intro b hb
    change b ∈ wordAt C h at hb
    simp only [wordAt,Array.getElem?_eq_getElem hh,Option.getD_some] at hb
    have := hv.2.2.1 C[h] (by simp) b hb
    omega
  · change (wordAt C h).length + rank (k,wordAt C h,entries C db) < _
    unfold volume at bound
    omega
  · change (raw C h).length + 2*rank (k,wordAt C h,entries C db) ≤ 2*volume N+1
    omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- StaticNodes
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open StaticErrataOracleIndex.Build (base raw fit capacity quarters small_corpus)
open Dispatch Native Fast
variable {w N a k p m h : ℕ} {x y ready : Config w}
  {C : Corpus} {db : Dictionary} {edit : Bool}
theorem records_of_nodes (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db)
    (hw : 20*Nat.clog 2 (N+a+3) ≤ w) (nodes : Nodes N k p m edit C db x) :
    records N a k edit C db m p x := by
  obtain ⟨dir,present,stable⟩ := nodes
  have wide : 5*Nat.clog 2 (N+a+3) ≤ w := by omega
  have cap := capacity hn wide
  have half := (quarters (fit hn wide).1).2
  obtain ⟨low,_,_⟩ := low_room edit hn hk hv hw
  unfold limit at low
  refine ⟨dir,present,?_⟩
  intro y agrees
  refine ⟨small_corpus hn hv wide,?_,?_,?_⟩
  · change (labels edit k (entries C db)).length < _
    omega
  · change 14*volume N+1 < _
    have := Nat.log_le_self 2 N
    unfold volume
    omega
  intro j rows addr off h
  obtain ⟨lo,hi,stored⟩ := stable j rows addr off h
  refine ⟨lo,show addr < p+5 by omega,?_⟩
  intro cells intact
  have eq : ∀ i, base w ≤ i → i < p → cells i = x.mem i := by
    intro i l r
    exact (intact i (by omega) (show i < p+5 by omega)).trans (agrees i l r)
  have ok := stored cells eq
  cases j with
  | zero => exact ok
  | succ j =>
    by_cases nil : rows = [] <;> simp only [nil,if_true,if_false] at ok ⊢ <;> exact ok
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- DispatchCoherent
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
variable {A : Arena w} {t : Task w} {sp k : ℕ} {db : List Entry}
variable {D : Desc} {m u : Heap w} {f : Link}
theorem actual_ticket {edit : Bool} {pat : Word} {τ : Ticket} (ne : db ≠ [])
    (ht : τ ∈ menu edit k db pat) : materialized edit k db τ := by
  rw [← vector_eq edit k db pat ne] at ht
  refine ⟨_,_,which_mode db pat,?_,?_,ht⟩
  · intro eq
    rw [eq,routeKey,if_neg (by decide)]
    unfold mode at eq
    split at eq
    · contradiction
    split at eq
    · assumption
    · contradiction
  · intro eq
    rw [eq,routeKey,if_pos rfl]
    exact Nat.succ_pos _
theorem child_growth (r pat : Word) (τ : Ticket) (hp : ∀ a ∈ pat, a+1 < 2^(w-1))
    (hr : ∀ a ∈ r, a+1 < 2^(w-1)) (hw : 1 < 2^(w-1)) :
    (Ticket.read r pat τ).2.1.length ≤ pat.length+1 ∧
      ∀ a ∈ (Ticket.read r pat τ).2.1, a+1 < 2^(w-1) := by
  let d := lcp r pat
  have cap : (r.drop d).headD 0 + 1 < 2^(w-1) := by
    cases h : r.drop d with
    | nil => exact hw
    | cons a as =>
      exact hr a (List.mem_of_mem_drop (by rw [h];simp : a ∈ r.drop d))
  have tl : ∀ a ∈ pat.take d, a+1 < 2^(w-1) := fun a h => hp _ (List.mem_of_mem_take h)
  have dl : ∀ a ∈ pat.drop d, a+1 < 2^(w-1) := fun a h => hp _ (List.mem_of_mem_drop h)
  have sl : ∀ a ∈ (pat.drop d).tail, a+1 < 2^(w-1) :=
    fun a h => dl _ (List.mem_of_mem_tail h)
  rcases τ with ⟨k,rows,op⟩
  unfold d at cap tl dl sl
  match op with
  | 0 | 1 | 2 | 3 | 4 | _+5 =>
    constructor
    · simp [Ticket.read,List.length_take,List.length_drop,List.length_tail] <;> omega
    · simp only [Ticket.read,List.forall_mem_append,List.forall_mem_cons]
      all_goals first | exact hp | exact tl | exact sl | exact dl | exact ⟨tl,sl⟩ |
        exact ⟨tl,cap,sl⟩ | exact ⟨tl,cap,dl⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
variable {A : Arena w} {t : Task w} {sp k : ℕ} {db : List Entry}
variable {D : Desc} {m u : Heap w} {f : Link}
set_option maxHeartbeats 900000 in
theorem flight_step {pat : Word} (ha : ValidArena A)
    (parent : inFlight A (k+1,pat,db) t sp m D)
    (lo : A.base ≤ sp) (room : sp+8*rank (k+1,pat,db) ≤ A.limit)
    (ne : db ≠ []) (hr : ∀ a ∈ ref db, a+1 < 2^(w-1))
    (edges : ∀ τ, materialized A.edit k db τ → A.present τ.k τ.rows (f τ).1 (f τ).2)
    (τ : Ticket) (hτ : τ ∈ menu A.edit k db pat) (c : Task w)
    (linked : Linked f τ (slot A.K A.base A.limit sp) c)
    (ht : Positioned A.C (slot A.K A.base A.limit sp) sp (D.length+2)
      (Ticket.read (ref db) pat τ) m u) :
    inUse A (Ticket.read (ref db) pat τ) c (sp+4) u := by
  obtain ⟨_,fixed,slots,clear,_,_,letters,size,len⟩ := parent
  change ∀ a ∈ pat, a+1 < 2^(w-1) at letters
  change pat.length + rank (k+1,pat,db) < 2^(w-1) at size
  obtain ⟨⟨F,tape,short,spell⟩,frame⟩ := ht
  have child : Ticket.read (ref db) pat τ ∈ siblings A.edit (k+1,pat,db) := by
    rw [← menu_read];exact List.mem_map_of_mem hτ
  have dec := child_rank _ _ _ child
  have above : A.limit + slotCount A.base A.limit ≤ slot A.K A.base A.limit sp := by
    unfold slot;omega
  have wc := ha.wide
  have bound : 4*(D.length+2) < slotSize A.K := by unfold slotSize;omega
  have heap : ∀ i, 128 ≤ i → i < A.base → u i = m i :=
    fun i h hl => frame i h (by omega) (by omega)
  have after := slot_next (K:=A.K) (limit:=A.limit) lo (show sp < sp+4 by omega)
  have ht := child_growth (w:=w) (ref db) pat τ letters hr (by omega)
  have pre := slots.1
  refine ⟨F,?_,?_,?_,?_,?_,spell,ht.2,?_,?_⟩
  · rw [linked.2.1,linked.2.2]
    exact edges _ (actual_ticket ne hτ)
  · exact fun i hi hl => (heap _ hi hl).trans (fixed i hi hl)
  · exact slots.frame (fun i h1 h2 => frame i (by omega) (by omega) (by omega))
  · exact clear.pass lo (fun i h1 _ => frame i (by omega) (by omega) (by omega))
  · rw [linked.1]
    exact ⟨tape,by omega⟩
  · have := ht.1;omega
  · omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
variable {A : Arena w} {t : Task w} {sp k : ℕ} {db : List Entry}
variable {D : Desc} {m u : Heap w} {f : Link}
theorem query_rank (k : ℕ) (pat : Word) (db : List Entry) (h : D.length+2*rank (k,pat,db) ≤ 2*A.K+1) :
    depth db.length ≤ A.K+1 ∧ rank (k,pat,db) ≤ A.K := by
  have r : rank (k,pat,db) ≤ A.K := by omega
  refine ⟨?_,r⟩
  by_cases he : db.length = 0
  · simp [depth,he]
  · simp only [rank,height,if_neg he] at r;omega
theorem static_leaf {pat : Word} {bound : ℕ} (ha : ValidArena A)
    (cost : (A.K+1)*Leaf.Growth.localTime A.K ≤ bound)
    (initial : assigned t x 0)
    (flight : inFlight A (k,pat,db) t sp x.mem D)
    (lo : 129 ≤ t.table.toNat)
    (flat : k = 0 ∨ db = [])
    (record : flatRecord A x.mem db t.table.toNat t.offset.toNat) :
    NodeImage {driverFor P b A with cost := bound} (Dispatch.allocation A) (k,pat,db) t sp x := by
  obtain ⟨_,_,_,_,source,spell,_,size,len⟩ := flight
  change Leaf.spell A.C D = pat at spell
  change pat.length + rank (k,pat,db) < 2^(w-1) at size
  obtain ⟨zero,present,offset,T,vector,rows,short⟩ := record
  have wc := ha.wide
  have tag : Tagged t.table.toNat 0 x :=
    ⟨by rw [initial.2.1],lo,zero,by omega⟩
  have src : Leaf.Tape w A.C (Leaf.regs x) (Leaf.regs x 17) D := by
    unfold Leaf.regs;rw [initial.1];exact source.1
  have sz : T.length = db.length := by
    have h := congrArg List.length rows
    rw [rowsOf,List.length_map,(sortRows_perm db).length_eq] at h;exact h
  have budget : Leaf.leafBudget D.length (2*A.K+1) T.length + 14 ≤ bound := by
    rw [sz]
    have cap := (query_rank (A:=A) (D:=D) k pat db len).1
    apply (Leaf.Growth.leaf_local (K:=A.K) (by omega) le_rfl).trans
    rw [Nat.mul_comm] at cost
    exact (Nat.mul_le_mul_left _ cap).trans cost
  refine ⟨⟨ha.small,by change pat.length < 2^(w-1);omega,_,D,spell,src,
    Or.inl ⟨flat,tag,present,ha.bound,?_,T,_,vector,rows,short,budget⟩⟩,
    Or.inl ⟨flat,_,tag,by change 5 ≤ bound;omega⟩⟩
  rw [initial.2.2.1];exact offset
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
variable {A : Arena w} {t : Task w} {sp k : ℕ} {db : List Entry}
variable {D : Desc} {m u : Heap w} {f : Link}
theorem key_fit {pat : Word} (letters : ∀ a ∈ pat, a+1 < 2^(w-1))
    (hr : (ref db).length+1 < 2^(w-1)) : routeKey db pat (mode db pat) < 2^(w-1) := by
  have := cut_left db pat
  unfold routeKey
  split
  · cases h : pat.drop (cut db pat) with
    | nil => change 1 < _;omega
    | cons a as => exact letters a (List.mem_of_mem_drop (by rw [h];simp : a ∈ pat.drop (cut db pat)))
  · omega
set_option maxHeartbeats 1300000 in
theorem static_inner {pat : Word} {bound : ℕ} (ha : ValidArena A)
    (cost : (A.K+1)*Leaf.Growth.localTime A.K ≤ bound)
    (initial : assigned t x 0) (stack : Stack x A.base A.limit sp)
    (flight : inFlight A (k+1,pat,db) t sp x.mem D)
    (room : sp+8*rank (k+1,pat,db) ≤ A.limit)
    (book : Dispatch.allocation A (k+1,pat,db) t sp x.mem =
      (slot A.K A.base A.limit sp,D.length+2))
    (lo : 129 ≤ t.table.toNat) (ne : db ≠ [])
    (record : innerRecord A x.mem k db t.table.toNat t.offset.toNat) :
    NodeImage {driverFor P b A with cost := bound} (Dispatch.allocation A) (k+1,pat,db) t sp x := by
  obtain ⟨_,_,slots,clean,source,spell,letters,size,len⟩ := id flight
  change Leaf.spell A.C D = pat at spell
  subst pat
  let pat := Leaf.spell A.C D
  let addr := t.table.toNat
  let flag := (x.mem (addr-1)).toNat
  let heap := slot A.K A.base A.limit sp
  change pat.length + rank (k+1,pat,db) < 2^(w-1) at size
  change D.length + 2*rank (k+1,pat,db) ≤ 2*A.K+1 at len
  change ∀ a ∈ pat, a+1 < 2^(w-1) at letters
  obtain ⟨addrFit,header,length,hr,count,rletters,offset,offFit,⟨ptr,pointer,root,cap,tape⟩,
      ⟨E,refTape,refBelow,reference,short⟩,f,routers,edges⟩ := record
  have wc := ha.wide
  have base := slots.2.1
  have low := stack.2.1
  have high := stack.2.2.1
  have addrW := stack.fit
  have room5 : addr+5 < 2^w := by unfold addr;omega
  have later : A.limit ≤ heap := by unfold heap slot;omega
  have tag : Tagged addr flag x :=
    ⟨by rw [initial.2.1],lo,rfl,refTape.bounds.2⟩
  have src : Leaf.Edit.Source w A.C (Leaf.regs x) (Leaf.regs x 17) D heap := by
    unfold Leaf.regs;rw [initial.1];exact source
  have refs : Leaf.Edit.Source w A.C (Leaf.regs x) flag E heap :=
    ⟨refTape,refBelow.trans_le (base.trans later)⟩
  have direct : DirectImage db addr ptr (locate (terminal (groups db)) A.tabs) x := by
    rw [← offset]
    exact ⟨tag.1,by unfold addr;omega,by omega,by rw [initial.2.2.1],offFit,count,pointer,root,cap,tape⟩
  have trees : RouteImage A.edit k db f addr x :=
    ⟨tag.1,by unfold addr;omega,room5,length,routers⟩
  have shortD : D.length ≤ 2*A.K+1 := by omega
  obtain ⟨hdepth,hrank⟩ := query_rank (A:=A) (D:=D) (k+1) pat db len
  have budget := Leaf.Growth.internal_local shortD short db.length
  rw [Nat.mul_comm] at cost
  have prices := budget.trans ((Nat.mul_le_mul_left _ hdepth).trans cost)
  have lim : (menu A.edit k db pat).length < 2^(w-1) := by
    rw [menu_limit];have := sibling_cap A.edit (k+1,pat,db);omega
  have hw := s4b_pow_half stack.1.2.2.2
  have hl := cut_left db pat
  have data : Routing A.C A.edit k A.base A.limit sp addr flag heap f db D E x :=
    ⟨ha.small,ne,tag,slots.scratch low high (by unfold addr;omega) header,later,
      clean.zeroes high shortD,slots.room high shortD,trees,src,refs,reference,by omega,
      by change pat.length < _;omega,by change cut db pat + 1 < _;omega,lim,key_fit letters hr⟩
  have price := max_le_iff.mp prices
  refine ⟨⟨ha.small,by change pat.length < _;omega,addr,D,rfl,src.1,
    Or.inr ⟨Nat.succ_pos _,ne,ptr,flag,E,tag,refTape,reference,data.refLen,direct,price.1⟩⟩,
    Or.inr ⟨k,db,D,E,addr,flag,heap,f,rfl,book,data,price.2,?_⟩⟩
  intro τ hτ c link u placed
  exact flight_step ha flight low room ne rletters edges τ hτ c link placed
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
theorem coherent_arena (P : OracleProgram) (b bound : ℕ) {A : Arena w} (ha : ValidArena A)
    (cost : (A.K+1)*Leaf.Growth.localTime A.K ≤ bound) :
    Coherent {driverFor P b A with cost := bound} (Dispatch.allocation A) := by
  rintro ⟨k,pat,db⟩ t sp x initial stack resident room
  change ∃ D, inFlight A (k,pat,db) t sp x.mem D at resident
  let D := resident.choose
  have h : inFlight A (k,pat,db) t sp x.mem D := resident.choose_spec
  obtain ⟨lo,_,node⟩ := ha.nodes k db _ _ h.1
  have data := node x.mem h.2.1
  cases k with
  | zero => exact static_leaf ha cost initial h lo (Or.inl rfl) data
  | succ k =>
    have book : Dispatch.allocation A (k+1,pat,db) t sp x.mem =
        (slot A.K A.base A.limit sp,D.length+2) := by
      unfold Dispatch.allocation;rw [dif_pos resident]
    by_cases empty : db = []
    · simp only [if_pos empty] at data
      exact static_leaf ha cost initial h lo (Or.inr empty) data
    · simp only [if_neg empty] at data
      exact static_inner ha cost initial stack h room book lo empty data
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- GeneralLayer
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open StaticErrataOracleIndex.Build (base Span Staged Indexed)
open Dispatch Native Fast
variable {w N a k p m h s : ℕ} {x y ready : Config w}
  {C : Corpus} {db : Dictionary} {edit : Bool}
theorem layout_records (body : OracleProgram) {d e : ℕ} (hd : 20 ≤ d) (he : 2 ≤ e) :
    RootLayout body d 25600 e (stored records) := by
  intro N a k edit C db hn hk hv w hw ready image h hh m p hdr x start stack task tape
  have wide := (Nat.mul_le_mul_right _ (show 5 ≤ d by omega)).trans hw
  obtain ⟨dir,ha,here⟩ := root_in_use hn hk hv wide image hh hdr start task tape
  let A := rootArena N k p edit C db x dir
  refine ⟨inUse A,Dispatch.allocation A,here,?_⟩
  exact coherent_arena (assembledCode body) (visitPC body) _ ha (arena_cost he)
structure Emitted (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary)
    (x : Config w) (s m p : ℕ) : Prop where
  src : Reg x 53 s
  root : Reg x 58 m
  scratch : Reg x 59 p
  one : Reg x 44 1
  above : base w ≤ s
  fits : s + 1 + imageSize edit k C db < 2^w
  count : Reg x s (imageSize edit k C db)
  ids : Indexed (base w) x.mem (s+1) (labels edit k (entries C db))
  high : base w ≤ p
  blank : ∀ j, p ≤ j → j < limit p N → x.mem j = 0
  slots : Slots N (volume N) p x
  nodes : Nodes N k p m edit C db x
theorem Emitted.indexed (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db)
    (hw : 20*Nat.clog 2 (N+a+3) ≤ w) (made : Emitted N k edit C db x s m p) :
    IndexedData (stored records) N a k edit C db x s m p := by
  have lo := (low_room edit hn hk hv hw).1
  unfold limit at lo
  have low : 131 + imageSize edit k C db ≤ base w := by unfold imageSize;omega
  have sep := low.trans made.high
  have room := made.slots.1.2.2.1
  unfold slotEnd at room
  exact ⟨made.src,made.root,made.scratch,made.one,made.above,made.fits,made.count,made.ids,
    sep,by omega,made.blank,fun _ hdr keep =>
      stored_of_data (records_of_nodes hn hk hv hw made.nodes) made.slots hdr low sep keep⟩
def Compile (body : OracleProgram) (d b e : ℕ) :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ y : Config w, Staged N k edit C db 40 y →
    ∃ t : ℕ, ∃ x : Config w, Span (assembledCode body) C y x t ∧
      x.pc = 40+body.length ∧ x.input = [] ∧
      (t : ℝ) ≤ ((db.length : ℝ)+1) * b * unit N k e ∧
      ∃ s m p, Emitted N k edit C db x s m p
theorem program_of_compile {body : OracleProgram} {d b e : ℕ} (hd : 20 ≤ d) (he : 2 ≤ e)
    (build : Compile body d b e) :
    LayerProgram (assembledCode body) 105 (factor (b+26+8+18) (3*25600+30+41) e) e d := by
  apply of_layout body d b 25600 e (stored records) hd _ (layout_records body hd he)
  intro N a k edit C db hn hk hv w hw y staged
  obtain ⟨t,x,path,pc,inp,cost,s,m,p,made⟩ := build N a k edit C db hn hk hv w hw y staged
  have wide := (Nat.mul_le_mul_right _ hd).trans hw
  exact ⟨t,x,path,pc,inp,cost,s,m,p,made.indexed hn hk hv wide⟩
theorem target_of_compile {body : OracleProgram} {d b e : ℕ} (hd : 20 ≤ d) (he : 2 ≤ e)
    (build : Compile body d b e) :
    ∃ (P : OracleProgram) (c A : ℝ) (e d : ℕ), LayerProgram P c A e d :=
  ⟨_,105,_,e,d,program_of_compile hd he build⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- SlotPrefix
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Dispatch (slotSize slotCount slotEnd)
open Assembly (limit volume)
variable {w b N s m p : ℕ} {P : OracleProgram} {x : Config w}
def prepareSlots (b : ℕ) := logSetup ++ (logLoop (b+2) ++ slotSetup)
theorem count_eq (N p : ℕ) :
    slotCount (p+5) (limit p N) = 32*(Nat.log 2 N+1)+1 := by
  unfold slotCount limit;omega
theorem size_eq (N : ℕ) : slotSize (volume N) = 32*(Nat.log 2 N+1)+13 := by
  unfold slotSize volume;omega
theorem prepareSlots_run (C : Corpus) (code : At P x.pc (prepareSlots x.pc))
    (hw : 1 ≤ w) (hn : 2 ≤ N) (low : 128 ≤ p) (small : N+2 < 2^(w-1))
    (room : slotEnd (volume N) (p+5) (limit p N) < 2^(w-1))
    (num : (x.mem 40).toNat=N) (one : (x.mem 44).toNat=1) (zero : (x.mem 45).toNat=0)
    (src : (x.mem 53).toNat=s) (root : (x.mem 58).toNat=m) (ptr : (x.mem 59).toNat=p) :
    ∃ y, Cost P C x y (5*Nat.log 2 N+23) ∧ y.pc=x.pc+26 ∧
      (y.mem 60).toNat=s ∧ (y.mem 61).toNat=m ∧ (y.mem 46).toNat=limit p N ∧
      (y.mem 58).toNat=slotSize (volume N) ∧ (y.mem 55).toNat=slotCount (p+5) (limit p N) ∧
      (y.mem 53).toNat=limit p N+slotCount (p+5) (limit p N) ∧
      ∀ i, (i=44 ∨ i=45 ∨ i=59 ∨ 128≤ i) → y.mem i=x.mem i := by
  have half := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show w-1≤w by omega)
  have ln := Nat.log_le_self 2 N
  obtain ⟨u,start,pc,two,counter,keep⟩ := logSetup_run C code.left (by omega) one zero
  have placed : At P (x.pc+2) (logLoop (x.pc+2)) := code.right.left
  obtain ⟨v,path,post,val,frame⟩ := log_run C placed hw pc (by omega : 0<N) small (s:=1)
    (by omega) (by rw [keep _ (by decide) (by decide),num]) counter two
    (by rw [keep _ (by decide) (by decide),one])
  have same (j : ℕ) (cond : j=44 ∨ j=45 ∨ j=53 ∨ j=58 ∨ j=59 ∨ 128≤ j) : v.mem j=x.mem j :=
    (frame j cond).trans (keep j (by omega) (by omega))
  have placed2 : At P v.pc slotSetup := by rw [post];exact code.right.right
  unfold slotEnd at room
  rw [count_eq] at room
  unfold limit at room
  obtain ⟨z,last,stop,outA,outB,addr,inc,cnt,source,stable⟩ :=
    slotSetup_run C (p:=p) (s:=s) (m:=m) (r:=Nat.log 2 N+1) placed2 (by omega) low
      (by rw [←src];exact BitVec.isLt _) (by rw [←root];exact BitVec.isLt _)
      (by rw [same _ (by omega),one]) (by rw [same _ (by omega),zero])
      (by rw [same _ (by omega),src]) (by rw [same _ (by omega),root])
      (by rw [same _ (by omega),ptr]) (by omega)
  exact ⟨z,((start.seq path).seq last).weaken (by omega),by omega,outA,outB,addr,
    by rw [size_eq,inc],by rw [count_eq,cnt],by rw [count_eq,source];rfl,
    fun i hi => (stable i (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (same i (by omega))⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- SlotCode
section
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Dispatch (slotSize slotCount slotEnd)
open Assembly (limit volume Slots)
variable {w b N s m p : ℕ} {P : OracleProgram} {x : Config w}
def slotCode (b : ℕ) := prepareSlots b ++ (vector (b+26) (b+32) ++ slotRestore)
theorem slotCode_length (b : ℕ) : (slotCode b).length=34 := rfl
theorem slotCode_run (C : Corpus) (code : At P x.pc (slotCode x.pc))
    (hw : 1 ≤ w) (hn : 2 ≤ N) (low : 128 ≤ p) (small : N+2 < 2^(w-1))
    (room : slotEnd (volume N) (p+5) (limit p N) < 2^(w-1))
    (num : (x.mem 40).toNat=N) (one : (x.mem 44).toNat=1) (zero : (x.mem 45).toNat=0)
    (src : (x.mem 53).toNat=s) (root : (x.mem 58).toNat=m) (ptr : (x.mem 59).toNat=p)
    (blank : ∀ j, p ≤ j → j < slotEnd (volume N) (p+5) (limit p N) → x.mem j=0) :
    ∃ y, Cost P C x y (240*(Nat.log 2 N+1)) ∧ y.pc=x.pc+34 ∧
      (y.mem 53).toNat=s ∧ (y.mem 58).toNat=m ∧ (y.mem 59).toNat=p ∧
      (y.mem 44).toNat=1 ∧ Slots N (volume N) p y ∧
      ∀ i, 128 ≤ i → i < limit p N → y.mem i=x.mem i := by
  let l := limit p N
  let n := slotCount (p+5) l
  let K := volume N
  have sz : n=32*(Nat.log 2 N+1)+1 := count_eq _ _
  have stride : slotSize K=32*(Nat.log 2 N+1)+13 := size_eq _
  have le : p+5 ≤ l := by unfold l limit;omega
  have half := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show w-1≤w by omega)
  have endFits : l+n+slotSize K*n < 2^(w-1) := room
  obtain ⟨u,path,pc,bakA,bakB,dst,inc,cnt,start,keep⟩ :=
    prepareSlots_run C code.left hw hn low small room num one zero src root ptr
  have vectorAt : At P (x.pc+26) (vector (x.pc+26) (x.pc+32)) := code.right.left
  obtain ⟨v,loop,result⟩ := pointer_run C n (slotSize K) vectorAt hw (by omega) (by omega)
    (by omega : 128 ≤ l) (by omega) (by omega : l+n+slotSize K*n < 2^w)
    pc cnt (by rw [keep 44 (by omega),one]) dst start inc
  have stable (i : ℕ) (hi : i≠46 ∧ i≠53 ∧ i≠55) (range : i<l ∨ l+n≤ i) :
      v.mem i=u.mem i := result.keep i hi.1 hi.2.1 hi.2.2 range
  have last : At P v.pc slotRestore := by rw [result.pc];exact code.right.right
  obtain ⟨y,back,stop,label,rootTag,restored⟩ :=
    slotRestore_run C (s:=s) (m:=m) last (by rw [←src];exact BitVec.isLt _)
      (by rw [←root];exact BitVec.isLt _)
      (by rw [stable _ (by omega) (by omega),keep _ (by omega),zero])
      (by rw [stable _ (by omega) (by omega),bakA])
      (by rw [stable _ (by omega) (by omega),bakB])
  have same (i : ℕ) (hi : i=44 ∨ i=59 ∨ 128≤ i) (range : i<l ∨ l+n≤ i) :
      y.mem i=x.mem i :=
    (restored i (by omega) (by omega)).trans ((stable i (by omega) range).trans (keep i (by omega)))
  refine ⟨y,((path.seq (loop.cost result.inp)).seq back).weaken (by omega),
    by rw [stop,result.pc],label,rootTag,by rw [same _ (by omega) (by omega),ptr],
    by rw [same _ (by omega) (by omega),one],⟨⟨by omega,le,room,?_⟩,?_⟩,
    fun i hi range => same i (by omega) (.inl range)⟩
  · intro sp left right
    have ok : sp-(p+5)<n := by unfold n l slotCount;omega
    rw [restored _ (by omega) (by omega)]
    exact result.data _ ok
  · intro i lo hi
    have after : l+n ≤ i := by unfold Dispatch.slot at lo;exact le_trans (Nat.le_add_right _ _) lo
    rw [same i (by omega) (.inr after), blank i (by omega) hi]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- ReadyNodes
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open StaticErrataOracleIndex.Build (base fit capacity quarters Cost slotCode slotCode_run)
open Dispatch (slotEnd slot_capacity)
open Fast (labels)
variable {w N a k p m s : ℕ} {x y : Config w} {P : OracleProgram}
  {C : Corpus} {db : Dictionary} {edit : Bool}
theorem Nodes.frame (h : Nodes N k p m edit C db x) (agree : Agrees p x y) :
    Nodes N k p m edit C db y := by
  obtain ⟨dir,present,stable⟩ := h
  refine ⟨dir,present,?_⟩
  intro j rows addr off here
  obtain ⟨lo,hi,record⟩ := stable j rows addr off here
  refine ⟨lo,hi,?_⟩
  intro cells keep
  have ok := record cells (fun i l r => (keep i l r).trans (agree i l r))
  cases j with
  | zero => exact ok
  | succ j =>
    by_cases nil : rows = [] <;> simp only [nil,if_true,if_false] at ok ⊢ <;> exact ok
theorem complete_slots (hn : 2 ≤ N) (hw : 20*Nat.clog 2 (N+a+3) ≤ w)
    (code : At P x.pc (slotCode x.pc)) (made : Built N k edit C db x s m p) :
    ∃ y, Cost P C x y (240*(Nat.log 2 N+1)) ∧ y.pc=x.pc+34 ∧ Emitted N k edit C db y s m p := by
  have wide : 5*Nat.clog 2 (N+a+3) ≤ w := by omega
  have cap := capacity hn wide
  have hw' := (fit hn wide).1
  have half := (quarters hw').2
  have room := slot_capacity (K:=volume N) le_rfl hw made.addr
  have low := made.above
  have size := made.fits
  obtain ⟨z,cost,pc,src,root,ptr,one,slots,keep⟩ :=
    slotCode_run C code (by omega) hn (by omega) (by omega) room
      made.num made.one made.zero made.src made.root made.scratch made.blank
  have hl : p < limit p N := by unfold limit;omega
  have upper : limit p N ≤ slotEnd (volume N) (p+5) (limit p N) := by unfold slotEnd;omega
  have half' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show w-1≤w by omega)
  change slotEnd (volume N) (p+5) (limit p N) < 2^(w-1) at room
  have agree : Agrees p x z := fun i li ri => keep i (by omega) (ri.trans hl)
  refine ⟨z,cost,pc,src,root,ptr,one,low,by omega,?_,?_,by omega,?_,slots,made.nodes.frame agree⟩
  · unfold Reg;rw [agree s low (by omega)];exact made.count
  · intro i hi
    obtain ⟨q,l,r,v,id⟩ := made.ids i hi
    change i < imageSize edit k C db at hi
    refine ⟨q,l,?_,?_⟩
    · rw [agree _ (by omega) (by omega)];exact v
    · rw [agree _ l r];exact id
  · intro j lo hi
    rw [keep j (by omega) hi,made.blank _ lo (hi.trans_le upper)]
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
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
theorem graph_factorial (edit : Bool) (hN : 2 ≤ N) (hd : db.length ≤ N)
    (hk : k ≤ Nat.log 2 N) (hK : K ≤ 4*depth N) :
    (catalogueSpace K (graph edit k db) : ℝ) ≤
      2+2400*(depth N:ℝ)*(PairedResources.F 105 (Real.logb 2 N) k * db.length) := by
  have h : (catalogueSpace K (graph edit k db) : ℝ) ≤
      2+2400*(depth N:ℝ)*((labels edit k db).length:ℝ) := by
    exact_mod_cast graph_space edit hd hk hK
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (length_bound_real edit k N db hd hN hk) (by positivity)) _)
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
open Dispatch (catalogueSpace graph graph_rows_lt graph_width graph_factorial)
open Fast (depth labels length_bound_real)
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
theorem quota_time (edit : Bool) (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db) :
    (quota N k edit C db : ℝ) ≤
      2600*((db.length : ℝ)+1)*F 105 (Real.logb 2 N) k * (depth N : ℝ) := by
  have rows : (entries C db).length ≤ N := by simpa [entries] using hv.2.2.2.1
  have cat := graph_factorial edit hn rows hk (K:=volume N) le_rfl
  have lab := length_bound_real edit k N (entries C db) rows hn hk
  have count : (entries C db).length = db.length := List.length_map _
  rw [count] at cat lab
  have hf := growth_one hn hk
  have hd : 1 ≤ (depth N:ℝ) := by simp [depth]
  have fg := one_le_mul_of_one_le_of_one_le hf hd
  have le := mul_le_mul_of_nonneg_left fg (Nat.cast_nonneg db.length)
  have le' := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ F 105 (Real.logb 2 N) k * db.length from mul_nonneg (by linarith) (by positivity))
  unfold quota imageSize
  push_cast
  linarith only [cat,lab,fg,le,le',Nat.cast_nonneg (α:=ℝ) db.length]
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- Wiring
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open StaticErrataOracleIndex.Build (base Staged Cost slotCode slotCode_length)
open Fast (depth)
open PairedResources (F)
variable {N a k t b f : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool}
def withSlots (core : OracleProgram) := core ++ slotCode (40+core.length)
theorem withSlots_length (core : OracleProgram) : (withSlots core).length=core.length+34 := by
  rw [withSlots,List.length_append,slotCode_length]
theorem combine_budget (hn : 2 ≤ N) (hk : k ≤ Nat.log 2 N) (hv : Valid N a C db)
    (ht : t ≤ b*quota N k edit C db*(depth N)^f+240*(Nat.log 2 N+1)) :
    (t:ℝ) ≤ ((db.length:ℝ)+1)*((2600*b+240:ℕ):ℝ)*unit N k (f+2) := by
  have time : (t:ℝ) ≤ (b:ℝ)*quota N k edit C db*(depth N:ℝ)^f + 240*(depth N:ℝ) := by
    unfold depth
    exact_mod_cast ht
  have hd : 1 ≤ (depth N:ℝ) := by simp [depth]
  have hf := growth_one hn hk
  have hpow := one_le_pow₀ hd (n:=f)
  have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (quota_time edit hn hk hv)
    (Nat.cast_nonneg b)) (show 0 ≤ (depth N:ℝ)^f by positivity)
  have gain := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ 2600*(b:ℝ)*(db.length+1)*F 105 (Real.logb 2 N) k*(depth N:ℝ)^(f+1)
      from by have : 0 ≤ F 105 (Real.logb 2 N) k := by linarith
              positivity)
  have margin := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (show 1 ≤ (db.length:ℝ)+1 by simp) hf)
      (one_le_pow₀ hd (n:=f+1))) (show 0 ≤ (depth N:ℝ) by positivity)
  unfold unit
  rw [←show (depth N:ℝ)=(Nat.log 2 N:ℝ)+1 by simp [depth]]
  push_cast
  simp only [pow_succ] at gain margin ⊢
  linarith only [time,q,gain,margin]
theorem compile_of_graph {core : OracleProgram} {d : ℕ}
    (hd : 20 ≤ d) (make : BuildGraph core d b f) :
    Compile (withSlots core) d (2600*b+240) (f+2) := by
  intro N a k ed C db hn hk hv w hw y staged
  let P := assembledCode (withSlots core)
  have installed : StaticErrataOracleIndex.Build.At P 40 (withSlots core) := (actual _).2.1
  obtain ⟨x,path,pc,s,m,p,space,built⟩ := make N a k ed C db hn hk hv w hw P installed.left y staged
  have wide := (Nat.mul_le_mul_right _ hd).trans hw
  have code : At P x.pc (slotCode x.pc) := by rw [pc];exact installed.right
  obtain ⟨z,tail,stop,ready⟩ := complete_slots hn wide code (built (quota_fits hn hk hv wide space))
  have joined := path.seq tail
  obtain ⟨t,ht,run⟩ := joined.ev
  exact ⟨t,z,run,by rw [stop,pc,withSlots_length];omega,joined.inp.trans staged.inp,
    combine_budget hn hk hv ht,s,m,p,ready⟩
theorem target_of_graph {core : OracleProgram} {d : ℕ}
    (hd : 20 ≤ d) (make : BuildGraph core d b f) :
    ∃ (P : OracleProgram) (c A : ℝ) (e d : ℕ), LayerProgram P c A e d :=
  target_of_compile hd (by omega) (compile_of_graph hd make)
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

theorem solution :
    ∃ (P : DynApproxIdx.Main.StaticErrataOracleIndex.OracleProgram) (c A : ℝ) (e d : ℕ),
      DynApproxIdx.Main.StaticErrataOracleIndex.LayerProgram P c A e d := by
  obtain ⟨core, d, b, f, hd, built⟩ := DynApproxIdx.Main.static_errata_graph_construction
  exact DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.target_of_graph hd built
