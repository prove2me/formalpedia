-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.RAM.prepare_compressed_y_order
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:17:01.614678+00:00
-- url     : https://prove2.me/submissions/c1df58fe-b2b1-4b4d-8cab-aaedf90c49ea

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree
import Theorems.hex_87.hex_13.Thm_DynApproxIdx_Main_RangeTree_RAM_sort_identifiers_by_x

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
@[simp] theorem addr_eq {f l b s g k a j : ℕ} :
    addr f l b s = addr g k a j ↔ f = g ∧ l = k ∧ b = a ∧ s = j := by simp [addr,Nat.pair_eq_pair]

theorem addr_ge (f l b s : ℕ) : 128 ≤ addr f l b s := by simp [addr]

theorem cap_gt_sigma (σ : ℕ) : σ < cap σ := by
  have pos : 0 < σ+3 := by omega
  have le : σ+3 ≤ (σ+3)^8 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 8)
  exact lt_of_lt_of_le (by omega : σ < σ+3) le

theorem words_point_le {pts : Points} {σ} (hw : BoundedWords (pointWords pts) σ) :
    pts.length ≤ σ ∧ ∀ p ∈ pts, p.1 ≤ σ ∧ p.2.1 ≤ σ ∧ p.2.2 ≤ σ := by
  refine ⟨hw _ (by simp [pointWords]),?_⟩
  intro p hp
  have inside (x : ℕ) (hx : x ∈ [p.1,p.2.1,p.2.2]) : x ≤ σ :=
    hw x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,hx⟩))
  exact ⟨inside _ (by simp),inside _ (by simp),inside _ (by simp)⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem cap_ge (σ : ℕ) : 128 < cap σ := by
  have := Nat.pow_le_pow_left (show 3 ≤ σ+3 by omega) 8
  norm_num at this
  exact lt_of_lt_of_le (by decide : 128 < 6561) this


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

theorem while_bounded {R : ℕ} {a b : Expr} {body : Cmd}
    (I : NatState → Prop) (potential : NatState → ℕ)
    (test : ∀ s, I s → a.small R s.mem ∧ b.small R s.mem)
    (exitCost : ∀ s, I s → 0 < potential s)
    (advance : ∀ s, I s → a.eval s.mem < b.eval s.mem →
      ∃ n t, BEval R body s n t ∧ I t ∧ 1+n+potential t ≤ potential s)
    (s : NatState) (inv : I s) :
    BRun R (.whileLt a b body) s (potential s) (fun t => I t ∧ b.eval t.mem ≤ a.eval t.mem) := by
  by_cases lt : a.eval s.mem < b.eval s.mem
  · obtain ⟨n,t,he,ht,hp⟩ := advance s inv lt
    obtain ⟨k,q,hq,hk,post⟩ := while_bounded I potential test exitCost advance t ht
    exact ⟨1+n+k,q,.more (test s inv) lt he hq,by omega,post⟩
  · exact ⟨1,s,.stop (test s inv) (by omega), exitCost s inv,inv,by omega⟩
termination_by potential s
decreasing_by omega

@[simp] theorem eval_address (m : ℕ → ℕ) (f l b s : Expr) :
    (address f l b s).eval m = addr (f.eval m) (l.eval m) (b.eval m) (s.eval m) := rfl
@[simp] theorem eval_table (m : ℕ → ℕ) (f l b s : Expr) :
    (table f l b s).eval m = m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) := rfl
@[simp] theorem addr_external (f l b s : ℕ) : Outside 64 (addr f l b s) := Or.inr (by simp [addr])
@[simp] theorem small_address (R : ℕ) (m) (f l b s : Expr) :
    (address f l b s).small R m ↔
      128 < R ∧ f.small R m ∧ l.small R m ∧ b.small R m ∧ s.small R m := Iff.rfl
@[simp] theorem small_table (R : ℕ) (m) (f l b s : Expr) :
    (table f l b s).small R m ↔
      (address f l b s).small R m ∧ m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) < R := by
  simp only [table, Expr.small, eval_address, addr_external, true_and]

@[simp] theorem natPut_here (s : NatState) (i x : ℕ) : (s.put i x).mem i = x := by simp [NatState.put]
theorem natPut_other (s : NatState) (j i x : ℕ) (h : i ≠ j) : (s.put j x).mem i = s.mem i := by
  simp [NatState.put,Function.update_of_ne h]

/-- Counted loops test before the first and after the last iteration.
The body preserves the counter and provides the invariant for its successor. -/
theorem forUp_bounded {R r N C} {lo hi : Expr} {body : Cmd}
    (I : ℕ → NatState → Prop) (s : NatState)
    (localReg : r < 64) (endSmall : N < R) (loSmall : lo.small R s.mem)
    (bounded : ∀ i st, I i st → i ≤ N ∧ st.mem r = i ∧ hi.eval st.mem = N ∧ hi.small R st.mem)
    (start : I (lo.eval s.mem) (s.put r (lo.eval s.mem)))
    (advance : ∀ i st, I i st → i < N → ∃ n u, BEval R body st n u ∧ n ≤ C ∧
      u.mem r = i ∧ I (i+1) (u.put r (i+1))) :
    BRun R (forUp r lo hi body) s (2+(N-lo.eval s.mem)*(C+2)) (I N) := by
  let J := fun st => I (st.mem r) st
  let potential := fun st : NatState => 1+(N-st.mem r)*(C+2)
  have stJ : J (s.put r (lo.eval s.mem)) := by simpa [J] using start
  have work := while_bounded (R := R) (a := Expr.reg r) (b := hi) (body := .seq body (incr r))
    J potential (fun st hj => by
      obtain ⟨hle,_,_,small⟩ := bounded _ _ hj
      exact ⟨⟨Or.inl localReg, hle.trans_lt endSmall⟩,small⟩)
    (fun st _ => by dsimp [potential]; omega) (fun st hj lt => by
      let i := st.mem r
      obtain ⟨_,_,eq,_⟩ := bounded _ _ hj
      have inside : i < N := by simpa [i,Expr.eval,eq] using lt
      obtain ⟨n,u,he,hn,hu,hnew⟩ := advance i st hj inside
      have inc : BEval R (incr r) u 1 (u.put r (i+1)) := by
        have hx : ((Expr.reg r)+1).small R u.mem := ⟨⟨Or.inl localReg,by omega⟩,by change 1<R; omega⟩
        simpa [incr, Expr.eval, Op.nat, hu] using (Executes.set (testOK := fun s a b => a.small R s.mem ∧ b.small R s.mem)
          (check := fun s e => e.small R s.mem) (readOK := fun x => x < R) (r := r) hx)
      refine ⟨n+1,_, .seq he inc, ?_, ?_⟩
      · simpa [J] using hnew
      · simp only [potential,natPut_here]
        change _ ≤ 1+(N-i)*(C+2)
        rw [show N-i = N-(i+1)+1 by omega,Nat.add_mul]
        omega) _ stJ
  obtain ⟨n,t,ht,hcost,j,done⟩ := work
  obtain ⟨le,_,eq,_⟩ := bounded _ _ j
  have endEq : t.mem r = N := by change _ ≤ t.mem r at done; omega
  refine ⟨1+n,t,.seq (.set loSmall) ht, ?_, endEq ▸ j⟩
  simp only [potential,natPut_here] at hcost
  omega

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

@[simp] theorem xOrder_length (pts : Points) : (xOrder pts).length = pts.length := by simp [xOrder]

theorem xOrder_ids {pts : Points} {i : ℕ} : i ∈ xOrder pts ↔ i < pts.length := by simp [xOrder]

theorem xOrder_nodup (pts : Points) : (xOrder pts).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_range)


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem point_key_bound {pts : Points} {σ i} (hw : BoundedWords (pointWords pts) σ) (hi : i < pts.length) :
    (point pts i).1 ≤ σ ∧ (point pts i).2.1 ≤ σ := by
  have hh := (words_point_le hw).2 _ (List.getElem_mem hi)
  simpa [point,List.getElem?_eq_getElem hi] using And.intro hh.1 hh.2.1


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem evalSet {R r e s v} (h : e.small R s.mem) (eq : e.eval s.mem = v) :
    BEval R (.set r e) s 1 (s.put r v) := eq ▸ Executes.set h

theorem smallReg {R r} {s : NatState} (hr : r < 64) (v : s.mem r < R) :
    (reg r).small R s.mem := ⟨Or.inl hr,v⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
structure Changes (allow : ℕ → Prop) (s t : NatState) : Prop where
  input : t.input = s.input
  output : t.output = s.output
  keep : ∀ a, ¬ allow a → t.mem a = s.mem a

theorem Changes.refl {W} (s : NatState) : Changes W s s := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Changes.trans {W s t u} (a : Changes W s t) (b : Changes W t u) : Changes W s u :=
  ⟨b.input.trans a.input,b.output.trans a.output,fun i h => (b.keep i h).trans (a.keep i h)⟩
theorem Changes.put {W s t i v} (h : Changes W s t) (hi : W i) : Changes W s (t.put i v) :=
  ⟨h.input,h.output,fun a ha => (natPut_other _ _ _ _ (fun (eq : a = i) => ha (eq.symm ▸ hi))).trans (h.keep a ha)⟩
theorem Changes.mono {W V s t} (h : Changes W s t) (sub : ∀ a, W a → V a) : Changes V s t :=
  ⟨h.input,h.output,fun a ha => h.keep a (fun h => ha (sub a h))⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
structure Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop where
  eval : e.eval s.mem = x
  small : e.small R s.mem

theorem Val.lit {R s x} (h : x < R) : Val R s (.lit x) x := ⟨rfl,h⟩
theorem Val.var {R s r x} (hr : r < 64) (hx : s.mem r = x) (h : x < R) : Val R s (reg r) x :=
  ⟨hx,Or.inl hr,hx ▸ h⟩
theorem Val.bin {R s e f x y} (a : Val R s e x) (op : Op) (b : Val R s f y) :
    Val R s (.bin op e f) (op.nat x y) :=
  ⟨congrArg₂ op.nat a.eval b.eval, a.small,b.small⟩
theorem Val.yes {R s a b av bv c d n t} (ha : Val R s a av) (hb : Val R s b bv)
    (lt : av < bv) (run : BEval R c s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .yes ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ lt) run
theorem Val.no {R s a b av bv c d n t} (ha : Val R s a av) (hb : Val R s b bv)
    (le : bv ≤ av) (run : BEval R d s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .no ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ le) run
theorem Val.assign {R s e x} (a : Val R s e x) (r : ℕ) : BEval R (.set r e) s 1 (s.put r x) :=
  evalSet a.small a.eval
theorem Val.store {R s a e ptr x} (ha : Val R s a ptr) (he : Val R s e x) (ext : Outside 64 ptr) :
    BEval R (.store a e) s 1 (s.put ptr x) := by
  rw [← ha.eval,← he.eval]; exact .store ha.small (ha.eval ▸ ext) he.small

theorem Val.addr {R s f l b j fv lv bv jv} (base : 128 < R) (hf : Val R s f fv)
    (hl : Val R s l lv) (hb : Val R s b bv) (hj : Val R s j jv) :
    Val R s (address f l b j) (DynApproxIdx.Main.RangeTree.addr fv lv bv jv) :=
  ⟨by rw [eval_address,hf.eval,hl.eval,hb.eval,hj.eval],base,hf.small,hl.small,hb.small,hj.small⟩

theorem Val.load {R s a ptr x} (h : Val R s a ptr) (ext : Outside 64 ptr)
    (hv : s.mem ptr = x) (hx : x < R) : Val R s (.load a) x := by
  refine ⟨by change s.mem (a.eval s.mem) = x; rw [h.eval,hv],h.small,h.eval ▸ ext,?_⟩
  rw [h.eval,hv]; exact hx


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

def Cmd.avoids (a : ℕ) : Cmd → Prop
  | .read r | .set r _ => r ≠ a
  | .store e _ => ∀ m, e.eval m ≠ a
  | .seq x y | .ifLt _ _ x y => x.avoids a ∧ y.avoids a
  | .whileLt _ _ x => x.avoids a
  | .skip | .write _ => True

theorem BEval.keep {R c s n t a} (he : BEval R c s n t) (h : c.avoids a) :
    t.mem a = s.mem a := by
  induction he with
  | skip | write | stop => rfl
  | set | read => exact natPut_other _ _ _ _ (Ne.symm h)
  | store => exact natPut_other _ _ _ _ (Ne.symm (h _))
  | seq _ _ ih jh => exact (jh h.2).trans (ih h.1)
  | yes _ _ _ ih => exact ih h.1
  | no _ _ _ ih => exact ih h.2
  | more _ _ _ _ ih jh => exact (jh h).trans (ih h)

private theorem sortArray_avoids (e : Expr) (x : ℕ) (g : ℕ) (hg : 16 ≤ g) :
    ∀ m : ℕ → ℕ, (address (15-Expr.reg 7) 0 0 e).eval m ≠ addr g 0 0 x := by
  intro m h
  have eq := (addr_eq.mp h).1
  change 15-m 7 = g at eq; omega

theorem sort_high {R s n t} (he : BEval R sortX s n t) (g j : ℕ) (hg : 16 ≤ g) :
    t.mem (addr g 0 0 j) = s.mem (addr g 0 0 j) := by
  apply he.keep
  have ge := addr_ge g 0 0 j
  simp only [sortX,mergeRuns,forUp,cmds,List.foldr_cons,List.foldr_nil,incr,Cmd.avoids]
  repeat' constructor
  all_goals first | exact sortArray_avoids _ _ _ hg | omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def idAt (pts : Points) (r : ℕ) := ((xOrder pts)[r]?).getD 0

def rankPoints (pts : Points) : Points := (List.range pts.length).map fun r =>
  ((point pts (idAt pts r)).2.1,(point pts r).2.1,0)

@[simp] theorem rankPoints_length (pts) : (rankPoints pts).length = pts.length := by simp [rankPoints]

theorem idAt_eq {pts r} (h : r < pts.length) :
    idAt pts r = (xOrder pts)[r]'(by simpa using h) := by
  simp [idAt,List.getElem?_eq_getElem (by simpa using h : r < (xOrder pts).length)]

theorem idAt_lt {pts r} (h : r < pts.length) : idAt pts r < pts.length := by
  rw [idAt_eq h]; exact xOrder_ids.mp (List.getElem_mem _)

theorem idAt_index {pts r} (h : r < pts.length) : (xOrder pts).idxOf (idAt pts r) = r := by
  rw [idAt_eq h]; simp [xOrder_nodup]

theorem idAt_eq_of_lookup {pts r i} (h : (xOrder pts)[r]? = some i) : idAt pts r = i := by
  simp [idAt,h]

theorem rank_point {pts r} (h : r < pts.length) :
    point (rankPoints pts) r = ((point pts (idAt pts r)).2.1,(point pts r).2.1,0) := by
  have hr : r < (rankPoints pts).length := by simpa using h
  unfold point; rw [List.getElem?_eq_getElem hr]; simp [rankPoints,point]

theorem rank_words {pts σ} (hw : BoundedWords (pointWords pts) σ) :
    BoundedWords (pointWords (rankPoints pts)) σ := by
  intro x hx
  simp only [pointWords,List.mem_cons,List.mem_flatMap] at hx
  rcases hx with eq|⟨p,hp,hx⟩
  · simpa [eq] using (words_point_le hw).1
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have inside := List.mem_range.mp hr
    have b₁ := (point_key_bound hw (idAt_lt inside)).2
    have b₂ := (point_key_bound hw inside).2
    simp at hx; omega

theorem ranked_y_stream (pts : Points) :
    (xOrder (rankPoints pts)).map (idAt pts) = Radix.yStream pts := by
  have all : (List.range pts.length).map (idAt pts) = xOrder pts := by
    apply List.ext_getElem
    · simp
    · intro r hr hr'; simp [idAt_eq (by simpa using hr' : r < pts.length)]
  unfold xOrder
  rw [rankPoints_length,List.map_mergeSort (s := fun i j => decide ((point pts i).2.1 ≤ (point pts j).2.1))
    (fun a ha b hb => by rw [rank_point (List.mem_range.mp ha),rank_point (List.mem_range.mp hb)])]
  rw [all]; rfl

theorem yRank_lookup {pts : Points} {j i : ℕ} (hi : (Radix.yStream pts)[j]? = some i) :
    (xOrder (rankPoints pts))[j]? = some ((xOrder pts).idxOf i) := by
  rw [← ranked_y_stream,List.getElem?_map] at hi
  cases h : (xOrder (rankPoints pts))[j]? with
  | none => simp [h] at hi
  | some r =>
    have eq : idAt pts r = i := by simpa [h] using hi
    have hr : r < pts.length := by
      have hh := xOrder_ids.mp (List.mem_of_getElem? h); simpa using hh
    rw [← eq,idAt_index hr]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

abbrev Cells := List (ℕ × ℕ)

def InRow (writes : ℕ → Cells) (j a : ℕ) := ∃ v, (a,v) ∈ writes j

structure ScanPrefix (src : NatState) (writes : ℕ → Cells) (j : ℕ) (s : NatState) : Prop where
  frame : Changes (fun a => a = 5 ∨ a = 20 ∨ ∃ k < j, InRow writes k a) src s
  values : ∀ k < j, ∀ a v, (a,v) ∈ writes k → s.mem a = v

theorem ScanPrefix.get {src w j s} (p : ScanPrefix src w j s) {a} (h5 : a ≠ 5) (h20 : a ≠ 20)
    (hrow : ∀ k < j, ¬ InRow w k a) : s.mem a = src.mem a :=
  p.frame.keep a (by rintro (eq|eq|⟨k,lt,hw⟩); exact h5 eq; exact h20 eq; exact hrow k lt hw)

theorem ScanPrefix.put5 {src w j s} (p : ScanPrefix src w j s)
    (hi : ∀ k < j, ∀ a v, (a,v) ∈ w k → 64 ≤ a) : ScanPrefix src w j (s.put 5 j) := by
  refine ⟨p.frame.put (Or.inl rfl),?_⟩
  intro k hk a v mem
  rw [natPut_other _ _ _ _ (by have := hi k hk a v mem; omega)]; exact p.values k hk a v mem

theorem scan_fill {R C N} {body : Cmd} {s : NatState} (w : ℕ → Cells)
    (size : s.mem 4 = N) (small : N < R)
    (far : ∀ j < N, ∀ a v, (a,v) ∈ w j → 64 ≤ a)
    (apart : ∀ i j, i < j → j < N → ∀ a, InRow w i a → ¬InRow w j a)
    (step : ∀ i t, ScanPrefix s w i t → t.mem 5 = i → i < N →
      ∃ k u, BEval R body t k u ∧ k ≤ C ∧ u.mem 5 = i ∧
        Changes (fun a => a = 20 ∨ InRow w i a) t u ∧ ∀ a v, (a,v) ∈ w i → u.mem a = v) :
    BRun R (forUp 5 0 (.reg 4) body) s (2+N*(C+2))
      (fun t => ScanPrefix s w N t ∧ t.mem 5 = N) := by
  let I := fun i t => ScanPrefix s w i t ∧ i ≤ N ∧ t.mem 5 = i
  have work := forUp_bounded (R := R) (r := 5) (N := N) (C := C) (lo := 0) (hi := .reg 4) (body := body)
    I s (by decide) small (by change 0<R; omega)
    (fun i t ⟨p,le,idx⟩ => by
      have eq := (p.get (by decide : 4 ≠ 5) (by decide) (fun k hk ⟨v,hv⟩ => by
        have := far k (by omega) 4 v hv; omega)).trans size
      exact ⟨le,idx,eq,Or.inl (by decide),eq ▸ small⟩)
    (by refine ⟨⟨(Changes.refl _).put (Or.inl rfl),?_⟩,Nat.zero_le _,natPut_here ..⟩
        intro k hk; exact (Nat.not_lt_zero _ hk).elim)
    (fun i t ⟨p,_,idx⟩ inside => by
      obtain ⟨k,u,he,hk,eq,fr,val⟩ := step i t p idx inside
      have p' : ScanPrefix s w (i+1) u := by
        constructor
        · apply Changes.trans (p.frame.mono ?_) (fr.mono ?_)
          · rintro a (rfl|rfl|⟨j,hj,h⟩)
            exact Or.inl rfl
            exact Or.inr (Or.inl rfl)
            exact Or.inr (Or.inr ⟨j,by omega,h⟩)
          · rintro a (rfl|h)
            exact Or.inr (Or.inl rfl)
            exact Or.inr (Or.inr ⟨i,by omega,h⟩)
        · intro j hj a v hv; by_cases eq : j=i
          · subst j; exact val a v hv
          · have old := p.values j (by omega) a v hv
            have ge := far j (by omega) a v hv
            rw [fr.keep a (fun h => h.elim (by omega) (apart j i (by omega) inside a ⟨v,hv⟩)),old]
      exact ⟨k,u,he,hk,eq,p'.put5 (fun j hj => far j (by omega)),by omega,natPut_here ..⟩)
  obtain ⟨k,t,he,hk,p,_,eq⟩ := work
  exact ⟨k,t,he,by change k ≤ 2+(N-0)*(C+2) at hk; omega,p,eq⟩

abbrev arr (f j : Expr) := table f 0 0 j
abbrev cell (f j : ℕ) := addr f 0 0 j
abbrev putArr (f j v : Expr) := setTable f 0 0 j v

theorem arrayVal {R s f j field rank x} (hf : Val R s f field) (hj : Val R s j rank) (base : 128 < R)
    (eq : s.mem (cell field rank) = x) (small : x < R) : Val R s (arr f j) x := by
  have z : Val R s 0 0 := Val.lit (by omega : 0 < R)
  exact (Val.addr base hf z z hj).load (addr_external ..) eq small

theorem arrayStore {R s f j v field rank x} (hf : Val R s f field) (hj : Val R s j rank)
    (hv : Val R s v x) (base : 128 < R) : BEval R (putArr f j v) s 1 (s.put (cell field rank) x) := by
  have z : Val R s 0 0 := Val.lit (by omega : 0 < R)
  exact (Val.addr base hf z z hj).store hv (addr_external ..)

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev gatherRow := cmds [.set 20 (arr (reg 7) (reg 5)),
  putArr 16 (reg 5) (reg 20), putArr 17 (reg 5) (arr 0 (reg 5)),
  putArr 18 (reg 5) (arr 1 (reg 20))]

def gatherCells (pts : Points) (r : ℕ) : Cells :=
  [(cell 16 r,idAt pts r),(cell 17 r,(point pts r).1),(cell 18 r,(point pts (idAt pts r)).2.1)]

@[simp] theorem gatherIn {pts j a} : InRow (gatherCells pts) j a ↔ a=cell 16 j ∨ a=cell 17 j ∨ a=cell 18 j := by
  simp [InRow,gatherCells,exists_or]

theorem unmodReg {w s i t} (p : ScanPrefix s w i t) (r : ℕ) (lo : r < 64)
    (r5 : r ≠ 5) (r20 : r ≠ 20) (far : ∀ k a, InRow w k a → 64 ≤ a) : t.mem r = s.mem r :=
  p.get r5 r20 (fun k _ h => (Nat.not_le_of_lt lo) (far k _ h))

theorem unmodCell {w s i t} (p : ScanPrefix s w i t) (f j : ℕ)
    (away : ∀ k < i, ¬InRow w k (cell f j)) : t.mem (cell f j) = s.mem (cell f j) :=
  p.get (by have := addr_ge f 0 0 j; change addr f 0 0 j ≠ 5; omega)
    (by have := addr_ge f 0 0 j; change addr f 0 0 j ≠ 20; omega) away

@[simp] theorem cellPut_reg (s : NatState) (f j r v : ℕ) (h : r < 64) :
    (s.put (cell f j) v).mem r = s.mem r :=
  natPut_other _ _ _ _ (by have := addr_ge f 0 0 j; unfold cell; omega)

@[simp] theorem regPut_cell (s : NatState) (f j r v : ℕ) (h : r < 64) :
    (s.put r v).mem (cell f j) = s.mem (cell f j) :=
  natPut_other _ _ _ _ (by have := addr_ge f 0 0 j; unfold cell; omega)

@[simp] theorem cellEq {f g i j : ℕ} : cell f i = cell g j ↔ f = g ∧ i = j := by simp [cell,addr_eq]

@[simp] theorem cellPut_other (s : NatState) (f j g i v : ℕ) (h : f ≠ g) :
    (s.put (cell f j) v).mem (cell g i) = s.mem (cell g i) :=
  natPut_other _ _ _ _ (by simp [Ne.symm h])

theorem gather_far {pts j a} (h : InRow (gatherCells pts) j a) : 64 ≤ a := by
  rcases gatherIn.mp h with rfl|rfl|rfl <;> exact (by decide : 64≤128).trans (addr_ge ..)

theorem gather_pass {pts σ s} (hw : BoundedWords (pointWords pts) σ) (h : SortedInput pts s) :
    BRun (cap σ) (forUp 5 0 (reg 4) gatherRow) s (2+pts.length*(4+2))
      (fun t => ScanPrefix s (gatherCells pts) pts.length t ∧ t.mem 5 = pts.length) := by
  obtain ⟨len,fb,empty,out,coords,sorted⟩ := h
  have capS := cap_gt_sigma σ; have base := cap_ge σ; have size := (words_point_le hw).1
  apply scan_fill (gatherCells pts) len (size.trans_lt capS)
  · intro j _ a v hv; exact gather_far ⟨v,hv⟩
  · intro i j lt _ a hi hj
    rcases gatherIn.mp hi with rfl|rfl|rfl <;> simp [gatherIn, Nat.ne_of_lt lt] at hj
  intro i t pre counter inside
  let id := idAt pts i
  have idlt := idAt_lt inside
  have f7 := unmodReg pre 7 (by decide) (by decide) (by decide) (fun _ _ h => gather_far h)
  have old (f j : ℕ) (lt : f<16) : t.mem (cell f j) = s.mem (cell f j) :=
    unmodCell pre f j (by intro k _; simp [show f ≠ 16 by omega,show f ≠ 17 by omega,show f ≠ 18 by omega])
  have tableId : t.mem (cell (s.mem 7) i) = id := by
    rw [old _ _ (by omega)]; apply sorted
    simp [id,idAt_eq inside,List.getElem?_eq_getElem (by simpa using inside : i < (xOrder pts).length)]
  let u := t.put 20 id
  let v := u.put (cell 16 i) id
  let z := v.put (cell 17 i) (point pts i).1
  let last := z.put (cell 18 i) (point pts id).2.1
  have idx : Val (cap σ) t (reg 5) i := .var (by decide) counter (by omega)
  have code₁ : BEval (cap σ) (.set 20 (arr (reg 7) (reg 5))) t 1 u :=
    (arrayVal (.var (by decide) f7 (by omega)) idx base tableId (by dsimp [id]; omega)).assign _
  have smallI : i<cap σ := by omega
  have smallId : id<cap σ := idlt.trans (size.trans_lt capS)
  have ixU : Val (cap σ) u (reg 5) i := .var (by decide) (by simpa [u,NatState.put] using counter) smallI
  have code₂ : BEval (cap σ) (putArr 16 (reg 5) (reg 20)) u 1 v :=
    arrayStore (.lit (by omega : 16<cap σ)) ixU (.var (by decide) (natPut_here ..) smallId) base
  have ixV : Val (cap σ) v (reg 5) i := .var (by decide) (by simpa [v,Expr.eval] using ixU.eval) smallI
  have vx : v.mem (cell 0 i) = (point pts i).1 := by
    simpa [v,u] using (old 0 i (by decide)).trans (coords i inside).1
  have code₃ : BEval (cap σ) (putArr 17 (reg 5) (arr 0 (reg 5))) v 1 z :=
    arrayStore (.lit (by omega : 17<cap σ)) ixV
      (arrayVal (.lit (by omega : 0<cap σ)) ixV base vx ((point_key_bound hw inside).1.trans_lt capS)) base
  have ixZ : Val (cap σ) z (reg 5) i := .var (by decide) (by simpa [z,Expr.eval] using ixV.eval) smallI
  have iyZ : Val (cap σ) z (reg 20) id := .var (by decide) (by simp [z,v,u]) smallId
  have vy : z.mem (cell 1 id) = (point pts id).2.1 := by
    simpa [z,v,u] using (old 1 id (by decide)).trans (coords id idlt).2
  have code₄ : BEval (cap σ) (putArr 18 (reg 5) (arr 1 (reg 20))) z 1 last :=
    arrayStore (.lit (by omega : 18<cap σ)) ixZ
      (arrayVal (.lit (by omega : 1<cap σ)) iyZ base vy ((point_key_bound hw idlt).2.trans_lt capS)) base
  refine ⟨4,last,.seq code₁ (.seq code₂ (.seq code₃ (.seq code₄ (.skip _)))),le_rfl,?_,?_,?_⟩
  · simpa [last,Expr.eval] using ixZ.eval
  · apply Changes.put (i := cell 18 i) _ (Or.inr (gatherIn.mpr (Or.inr (Or.inr rfl))))
    apply Changes.put (i := cell 17 i) _ (Or.inr (gatherIn.mpr (Or.inr (Or.inl rfl))))
    apply Changes.put (i := cell 16 i) _ (Or.inr (gatherIn.mpr (Or.inl rfl)))
    exact (Changes.refl t).put (Or.inl rfl)
  · intro a value hv
    simp only [gatherCells,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with he|he|he <;> cases he <;> simp [last,z,v,u,id]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def twoCells (f g : ℕ) (A B X Y : ℕ → ℕ) (i : ℕ) : Cells := [(cell f (A i),X i),(cell g (B i),Y i)]

@[simp] theorem twoIn {f g A B X Y j a} :
    InRow (twoCells f g A B X Y) j a ↔ a=cell f (A j) ∨ a=cell g (B j) := by
  simp [InRow,twoCells,exists_or]

theorem twoFar {f g A B X Y j a} (h : InRow (twoCells f g A B X Y) j a) : 64 ≤ a := by
  rcases twoIn.mp h with rfl|rfl <;> exact (by decide : 64≤128).trans (addr_ge ..)

theorem twoScan {N R f g : ℕ} {A B X Y : ℕ → ℕ} {a b x y : Expr}
    (s : NatState) (size : s.mem 4 = N) (small : N<R) (base : 128<R)
    (sf : f<R) (sg : g<R) (diff : f ≠ g)
    (uniqA : ∀ i j, i<j → j<N → A i ≠ A j) (uniqB : ∀ i j, i<j → j<N → B i ≠ B j)
    (src : ∀ i t, ScanPrefix s (twoCells f g A B X Y) i t → t.mem 5 = i → i<N →
      let u := t.put (cell f (A i)) (X i)
      Val R t a (A i) ∧ Val R t x (X i) ∧ Val R u b (B i) ∧ Val R u y (Y i)) :
    BRun R (forUp 5 0 (reg 4) (cmds [putArr (.lit f) a x,putArr (.lit g) b y])) s (2+N*(2+2))
      (fun t => ScanPrefix s (twoCells f g A B X Y) N t ∧ t.mem 5 = N) := by
  apply scan_fill _ size small
  · intro j _ ptr v hv; exact twoFar ⟨v,hv⟩
  · intro i j lt hj ptr ha hb
    rcases twoIn.mp ha with rfl|rfl <;> simp [diff,Ne.symm diff,uniqA i j lt hj,uniqB i j lt hj] at hb
  intro i t pre eq inside
  obtain ⟨va,vx,vb,vy⟩ := src i t pre eq inside
  let u := t.put (cell f (A i)) (X i)
  let v := u.put (cell g (B i)) (Y i)
  have he₁ := arrayStore (Val.lit sf) va vx base
  have he₂ := arrayStore (Val.lit sg) vb vy base
  refine ⟨2,v,.seq he₁ (.seq he₂ (.skip _)),le_rfl,by simpa [v,u] using eq,?_,?_⟩
  · apply Changes.put (i := cell g (B i)) _ (Or.inr (twoIn.mpr (Or.inr rfl)))
    exact (Changes.refl _).put (Or.inr (twoIn.mpr (Or.inl rfl)))
  · intro ptr value hv
    simp only [twoCells,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with he|he <;> cases he <;> simp [v,u,diff,Ne.symm diff]

theorem twoOutside {f g A B X Y j src t} (p : ScanPrefix src (twoCells f g A B X Y) j t)
    (u i : ℕ) (df : u≠f) (dg : u≠g) : t.mem (cell u i) = src.mem (cell u i) :=
  unmodCell p u i (by simp [df,dg])

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def SavedXY (pts : Points) (s : NatState) : Prop :=
  ∀ r < pts.length, s.mem (cell 16 r) = idAt pts r ∧ s.mem (cell 17 r) = (point pts r).1 ∧
    s.mem (cell 18 r) = (point pts (idAt pts r)).2.1

abbrev tempKey (pts : Points) (i : ℕ) := (point pts (idAt pts i)).2.1

private theorem prepare_run {pts σ s} (hw : BoundedWords (pointWords pts) σ) (h : SortedInput pts s) :
    BRun (cap σ) prepareYSort s (4+10*pts.length) (fun u =>
      SavedXY pts u ∧ InputPrefix (rankPoints pts) (rankPoints pts).length u) := by
  obtain ⟨n,t,he,hn,pre,_⟩ := gather_pass hw h
  have ts : t.mem 4 = pts.length := (unmodReg pre 4 (by decide) (by decide) (by decide)
    (fun _ _ h => gather_far h)).trans h.1
  have saved : SavedXY pts t := by
    intro i hi
    exact ⟨pre.values i hi _ _ (by simp [gatherCells]),pre.values i hi _ _ (by simp [gatherCells]),
      pre.values i hi _ _ (by simp [gatherCells])⟩
  have size := (words_point_le hw).1; have base := cap_ge σ; have capS := cap_gt_sigma σ
  have ns := size.trans_lt capS
  have work := twoScan (f := 0) (g := 7) (A := id) (B := id) (X := tempKey pts) (Y := id)
    (a := reg 5) (b := reg 5) (x := arr 18 (reg 5)) (y := reg 5) t ts ns base
    (by omega) (by omega) (by decide) (fun _ _ lt _ => lt.ne) (fun _ _ lt _ => lt.ne)
    (fun i z p eq lt => by
      have idx : Val (cap σ) z (reg 5) i := .var (by decide) eq (lt.trans ns)
      have read := (twoOutside p 18 i (by decide) (by decide)).trans (saved i lt).2.2
      have small := (point_key_bound hw (idAt_lt lt)).2.trans_lt capS
      have counter : Val (cap σ) (z.put (cell 0 i) (tempKey pts i)) (reg 5) i :=
        .var (by decide) (by simpa using eq) (lt.trans ns)
      exact ⟨idx,arrayVal (.lit (by omega : 18<cap σ)) idx base read small,counter,counter⟩)
  obtain ⟨k,u,hr,hk,q,last⟩ := work
  refine ⟨n+(k+0),u,.seq he (.seq hr (.skip _)),by omega,?_,?_⟩
  · intro j hj
    rw [twoOutside q 16 j (by decide) (by decide),twoOutside q 17 j (by decide) (by decide),
      twoOutside q 18 j (by decide) (by decide)]
    exact saved j hj
  · have us : u.mem 4 = pts.length := (unmodReg q 4 (by decide) (by decide) (by decide)
        (fun _ _ hh => twoFar hh)).trans ts
    simp only [InputPrefix,rankPoints_length]
    refine ⟨le_rfl,us,last,?_,q.frame.output.trans (pre.frame.output.trans h.2.2.2.1),?_⟩
    · simpa only [← rankPoints_length pts,List.drop_length,List.flatMap_nil] using
        q.frame.input.trans (pre.frame.input.trans h.2.2.1)
    · intro i hi
      rw [rank_point hi]
      have one := (twoOutside q 1 i (by decide) (by decide)).trans
        (unmodCell pre 1 i (by simp))
      exact ⟨q.values i hi _ _ (by simp [twoCells]),one.trans (h.2.2.2.2.1 i hi).2,
        q.values i hi _ _ (by simp [twoCells])⟩

private theorem restore_run {pts σ s} (hw : BoundedWords (pointWords pts) σ)
    (h : SortedInput (rankPoints pts) s) (saved : SavedXY pts s) :
    BRun (cap σ) restoreX s (2+pts.length*(2+2)) (OrderedXY pts) := by
  obtain ⟨len,fb,empty,out,coords,sorted⟩ := h
  rw [rankPoints_length] at len coords
  have size := (words_point_le hw).1; have base := cap_ge σ; have capS := cap_gt_sigma σ
  have ns := size.trans_lt capS
  have work := twoScan (f := 0) (g := 2) (A := id) (B := idAt pts) (X := fun r => (point pts r).1) (Y := id)
    (a := reg 5) (b := arr 16 (reg 5)) (x := arr 17 (reg 5)) (y := reg 5) s len ns base
    (by omega) (by omega) (by decide) (fun _ _ lt _ => lt.ne)
    (fun i j lt hj eq => by
      have a := idAt_index (pts := pts) (lt.trans hj); have b := idAt_index (pts := pts) hj
      rw [eq,b] at a; omega)
    (fun i t p eq lt => by
      have idx : Val (cap σ) t (reg 5) i := .var (by decide) eq (lt.trans ns)
      have xeq := (twoOutside p 17 i (by decide) (by decide)).trans (saved i lt).2.1
      have ieq := (twoOutside p 16 i (by decide) (by decide)).trans (saved i lt).1
      let u := t.put (cell 0 i) (point pts i).1
      have ctr : Val (cap σ) u (reg 5) i := .var (by decide) (by simpa [u] using eq) (lt.trans ns)
      have ieq' : u.mem (cell 16 i) = idAt pts i := by simpa [u] using ieq
      exact ⟨idx,arrayVal (.lit (by omega : 17<cap σ)) idx base xeq ((point_key_bound hw lt).1.trans_lt capS),
        arrayVal (.lit (by omega : 16<cap σ)) ctr base ieq' ((idAt_lt lt).trans ns),ctr⟩)
  obtain ⟨k,u,he,hk,p,_⟩ := work
  have reg7 := unmodReg p 7 (by decide) (by decide) (by decide) (fun _ _ h => twoFar h)
  refine ⟨k,u,he,hk,(unmodReg p 4 (by decide) (by decide) (by decide) (fun _ _ h => twoFar h)).trans len,
    reg7 ▸ fb,p.frame.input.trans empty,p.frame.output.trans out,?_,?_,?_⟩
  · intro i hi; obtain ⟨_,y⟩ := coords i hi
    rw [rank_point hi] at y
    exact ⟨p.values i hi _ _ (by simp [twoCells]),(twoOutside p 1 i (by decide) (by decide)).trans y⟩
  · intro r i hr
    have inside : r < pts.length := by simpa using (List.getElem?_eq_some_iff.mp hr).1
    have eq := idAt_eq_of_lookup hr
    rw [← eq]
    exact ⟨p.values r inside _ _ (by simp [twoCells]),(twoOutside p 16 r (by decide) (by decide)).trans (saved r inside).1⟩
  · intro j i hi
    rw [reg7,twoOutside p (s.mem 7) j (by omega) (by omega)]
    exact sorted _ _ (yRank_lookup hi)

theorem compressed_y_order (sx : SortXTrace) : YSetupTrace := by
  obtain ⟨X,hx⟩ := sx
  refine ⟨X+16,?_⟩
  intro pts σ hw s st
  obtain ⟨i,u,hi,bi,saved,input⟩ := prepare_run hw st
  obtain ⟨j,v,hj,bj,sorted⟩ := hx (rankPoints pts) σ (rank_words hw) u input
  have fr : SavedXY pts v := by
    intro r hr
    rw [sort_high hj 16 r (by decide),sort_high hj 17 r (by decide),sort_high hj 18 r (by decide)]
    exact saved r hr
  obtain ⟨k,t,hk,bk,post⟩ := restore_run hw sorted fr
  refine ⟨i+(j+(k+0)),t,.seq hi (.seq hj (.seq hk (.skip _))),?_,post⟩
  rw [rankPoints_length] at bj
  have lower : 0 < H pts.length := by simp [H]
  have bc : i+k ≤ 16*(pts.length+1)*H pts.length :=
    (by omega : i+k ≤ 16*(pts.length+1)).trans (Nat.le_mul_of_pos_right _ lower)
  simp only [Nat.add_mul]; omega

end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : YSetupTrace := by
  exact compressed_y_order sort_identifiers_by_x
