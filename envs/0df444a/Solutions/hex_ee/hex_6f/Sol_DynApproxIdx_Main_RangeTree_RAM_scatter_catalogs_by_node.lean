-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.RAM.scatter_catalogs_by_node
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:25:15.413142+00:00
-- url     : https://prove2.me/submissions/8bcaccfd-8543-4810-8c47-c039c20a5d01

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree
import Theorems.hex_65.hex_40.Thm_DynApproxIdx_Main_RangeTree_RAM_radix_bucket_correct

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

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem cap_linear (σ : ℕ) : 8*(σ+1)+128 < cap σ := by
  have hp := Nat.pow_le_pow_right (n := σ+3) (by omega) (by decide : 5 ≤ 8)
  change _ < (σ+3)^8
  exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (σ^3),Nat.zero_le (σ^4),Nat.zero_le (σ^5)] : 8*(σ+1)+128 < (σ+3)^5) hp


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

@[simp] theorem xOrder_length (pts : Points) : (xOrder pts).length = pts.length := by simp [xOrder]

theorem xOrder_ids {pts : Points} {i : ℕ} : i ∈ xOrder pts ↔ i < pts.length := by simp [xOrder]

theorem xOrder_nodup (pts : Points) : (xOrder pts).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_range)

@[simp] theorem catalog_length (pts : Points) (l b : ℕ) :
    (catalog pts l b).length = min (2^l) (pts.length-b*2^l) := by simp [catalog]

theorem catalog_mem_lt {pts : Points} {l b i : ℕ} (hm : i ∈ catalog pts l b) : i < pts.length :=
  xOrder_ids.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_mergeSort.mp hm)))

theorem catalog_nodup (pts : Points) (l b : ℕ) : (catalog pts l b).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (xOrder_nodup pts).drop.take

theorem catalog_singleton {pts : Points} {b : ℕ} (h : b < pts.length) :
    catalog pts 0 b = [(xOrder pts)[b]'(by simpa using h)] := by
  have hb : b < (xOrder pts).length := by simpa using h
  unfold catalog; simp only [pow_zero,mul_one]; rw [List.drop_eq_getElem_cons hb]; change [_].mergeSort _ = _; simp

theorem full_nextLive {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) (j : ℕ) :
    nextLive ids S j = succID ids j := by
  classical
  by_cases inside : j+1 < ids.length
  · have hm := all _ (List.getElem_mem inside)
    simp only [nextLive,succID,List.drop_eq_getElem_cons inside,List.find?_cons, hm,decide_true,
      List.getElem?_eq_getElem inside]
  · have le : ids.length ≤ j+1 := by omega
    simp [nextLive,succID,List.drop_eq_nil_of_le le,List.getElem?_eq_none le]

theorem full_occupied {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) {k r : ℕ}
    (inside : r*2^k < ids.length) : occupied ids S k r = 1 := by
  classical
  have len : 0 < ((ids.drop (r*2^k)).take (2^k)).length := by
    simp only [List.length_take,List.length_drop]; have := Nat.two_pow_pos k; omega
  let piece := (ids.drop (r*2^k)).take (2^k)
  have mem := List.getElem_mem len
  exact if_pos ⟨piece[0],mem,all _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))⟩

def AlwInit (l b a : ℕ) := 15 ≤ a ∧ a ≤ 19 ∨ ∃ f j, 4 ≤ f ∧ f ≤ 6 ∧ a = addr f l b j

theorem init_reg {l b r} (h : r < 15) : ¬ AlwInit l b r := by
  rintro (hr|⟨f,j,_,_,eq⟩)
  · omega
  · have := addr_ge f l b j; omega

theorem init_cell {l b f i} (h : f < 4) : ¬ AlwInit l b (addr f l b i) := by
  rintro (hr|⟨g,j,lo,_,eq⟩)
  · have := addr_ge f l b i; omega
  · have := (addr_eq.mp eq).1; omega

theorem init_allow_reg {l b r} (lo : 15 ≤ r) (hi : r ≤ 19) : AlwInit l b r := Or.inl ⟨lo,hi⟩
theorem init_allow_cell {l b f j} (lo : 4 ≤ f) (hi : f ≤ 6) : AlwInit l b (addr f l b j) :=
  Or.inr ⟨f,j,lo,hi,rfl⟩

/-- The identifiers have already been stored in y-order. -/
structure CatalogInput (R l b : ℕ) (ids : List ℕ) (s : NatState) : Prop where
  level : s.mem 12 = l
  block : s.mem 13 = b
  length : s.mem 14 = ids.length
  width : s.mem 8 = 2^l
  fits : ids.length ≤ 2^l
  bound : 2*2^l + l + b + 130 < R
  items : ∀ x ∈ ids, x+1 < R
  nodup : ids.Nodup
  slots : ∀ j (hj : j < ids.length), s.mem (addr 3 l b j) = ids[j]

theorem CatalogInput.frame {R l b ids s t} (h : CatalogInput R l b ids s)
    (w : Changes (AlwInit l b) s t) : CatalogInput R l b ids t := by
  refine ⟨(w.keep _ (init_reg (by decide))).trans h.level,(w.keep _ (init_reg (by decide))).trans h.block,
    (w.keep _ (init_reg (by decide))).trans h.length,(w.keep _ (init_reg (by decide))).trans h.width,
    h.fits,h.bound,h.items,h.nodup,?_⟩
  intro j hj; rw [w.keep _ (init_cell (by decide))]; exact h.slots j hj

def Threads (ids : List ℕ) (l b limit : ℕ) (s : NatState) : Prop :=
  ∀ j (hj : j < ids.length), j < limit →
    s.mem (addr 4 l b ids[j]) = j ∧ s.mem (addr 5 l b j) = succID ids j

def Bits (ids : List ℕ) (l b limit : ℕ) (s : NatState) : Prop :=
  ∀ k < limit, ∀ r, r*2^k < ids.length → s.mem (addr 6 l b (Nat.pair k r)) = 1

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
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

abbrev cf (f j : Expr) := table f (reg 12) (reg 13) j
abbrev cfWrite (f j v : Expr) := setTable f (reg 12) (reg 13) j v

theorem CatalogInput.addr {R s l b ids j i} (h : CatalogInput R l b ids s)
    (f : ℕ) (hf : f < R) (hj : Val R s j i) :
    Val R s (address (.lit f) (reg 12) (reg 13) j) (addr f l b i) := by
  have bound := h.bound
  exact Val.addr (by omega) (.lit hf) (.var (by decide) h.level (by omega))
    (.var (by decide) h.block (by omega)) hj

theorem CatalogInput.slot {R s l b ids j i} (h : CatalogInput R l b ids s)
    (hj : Val R s j i) (hi : i < ids.length) : Val R s (cf 3 j) ids[i] := by
  have bound := h.bound; have item := h.items _ (List.getElem_mem hi)
  exact (h.addr 3 (by omega) hj).load (addr_external ..) (h.slots i hi) (by omega)

theorem CatalogInput.store {R s l b ids j i v x} (h : CatalogInput R l b ids s)
    (f : ℕ) (hf : f < R) (hj : Val R s j i) (hv : Val R s v x) :
    BEval R (cfWrite (.lit f) j v) s 1 (s.put (DynApproxIdx.Main.RangeTree.addr f l b i) x) :=
  (h.addr f hf hj).store hv (addr_external ..)

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev setSucc := Cmd.ifLt (reg 15+1) (reg 14)
  (cfWrite 5 (reg 15) (cf 3 (reg 15+1)+1)) (cfWrite 5 (reg 15) 0)
abbrev threadItem := cmds [cfWrite 4 (cf 3 (reg 15)) (reg 15),setSucc]
abbrev threadCmd := forUp 15 0 (reg 14) threadItem

theorem threads_reg {ids l b n s r v} (h : Threads ids l b n s) (hr : r < 64) :
    Threads ids l b n (s.put r v) := by
  intro j hj lim
  have away (f i) : addr f l b i ≠ r := by have := addr_ge f l b i; omega
  rw [natPut_other _ _ _ _ (away 4 ids[j]),natPut_other _ _ _ _ (away 5 j)]; exact h j hj lim

private theorem threadItem_run {R l b ids s j} (h : CatalogInput R l b ids s)
    (hj : j < ids.length) (hjv : s.mem 15 = j) (prev : Threads ids l b j s) :
    ∃ t, BEval R threadItem s 3 t ∧ Changes (AlwInit l b) s t ∧ t.mem 15 = j ∧
      Threads ids l b (j+1) t := by
  have fit := h.fits; have bound := h.bound
  let x := ids[j]
  let u := s.put (addr 4 l b x) j
  let t := u.put (addr 5 l b j) (succID ids j)
  have vs : Val R s (reg 15) j := .var (by decide) hjv (by omega)
  have inverse : BEval R (cfWrite 4 (cf 3 (reg 15)) (reg 15)) s 1 u :=
    h.store 4 (by omega) (h.slot vs hj) vs
  have wu : Changes (AlwInit l b) s u :=
    (Changes.refl _).put (init_allow_cell (by decide) (by decide))
  have hu := h.frame wu
  have eq15 : u.mem 15 = j :=
    (natPut_other _ _ _ _ (by have := addr_ge 4 l b x; omega)).trans hjv
  have vj : Val R u (reg 15) j := .var (by decide) eq15 (by omega)
  have one : Val R u 1 1 := .lit (by omega : (1:ℕ)<R)
  have vj1 : Val R u (reg 15+1) (j+1) := vj.bin .add one
  have vn : Val R u (reg 14) ids.length := .var (by decide) hu.length (by omega)
  have branch : BEval R setSucc u 2 t := by
    by_cases next : j+1 < ids.length
    · have value : succID ids j = ids[j+1]+1 := by simp [succID,List.getElem?_eq_getElem next]
      have write := hu.store 5 (by omega) vj ((hu.slot vj1 next).bin .add one)
      refine vj1.yes (n := 1) vn next ?_
      unfold t; rw [value]; exact write
    · have value : succID ids j = 0 := by simp [succID,List.getElem?_eq_none (by omega : ids.length ≤ j+1)]
      refine vj1.no (n := 1) vn (by omega) ?_
      unfold t; rw [value]; exact hu.store 5 (by omega) vj (Val.lit (x := 0) (by omega))
  refine ⟨t,.seq inverse (.seq branch (.skip _)),wu.put (init_allow_cell (by decide) (by decide)),
    (natPut_other _ _ _ _ (by have := addr_ge 5 l b j; omega)).trans eq15,?_⟩
  intro i hi hlim
  by_cases eq : i = j
  · subst i; simp [t,u,x,NatState.put,addr_eq]
  · have ne : ids[i] ≠ ids[j] := fun same => eq (h.nodup.getElem_inj_iff.mp same)
    simpa [t,u,x,NatState.put,Function.update_of_ne,addr_eq,eq,ne] using prev i hi (by omega)

theorem thread_catalog {R l b ids s} (h : CatalogInput R l b ids s) :
    BRun R threadCmd s (2+5*ids.length)
      (fun t => Changes (AlwInit l b) s t ∧ Threads ids l b ids.length t) := by
  let I := fun j t => Changes (AlwInit l b) s t ∧ Threads ids l b j t ∧
    j ≤ ids.length ∧ t.mem 15 = j
  have fit := h.fits; have bound := h.bound
  have work := forUp_bounded (R := R) (r := 15) (N := ids.length) (C := 3)
    (lo := 0) (hi := reg 14) (body := threadItem) I s (by decide) (by omega) (by change 0<R; omega)
    (fun j t ⟨fr,_,le,idx⟩ => ⟨le,idx,(h.frame fr).length,Or.inl (by decide),
      (h.frame fr).length ▸ (by omega : ids.length < R)⟩)
    (by refine ⟨(Changes.refl _).put (init_allow_reg (by decide) (by decide)),?_,by change 0≤_; omega,natPut_here ..⟩
        intro j hj hl; change j<0 at hl; omega)
    (fun j t ⟨fr,prev,_,idx⟩ lt => by
      obtain ⟨u,he,change,eq,post⟩ := threadItem_run (h.frame fr) lt idx prev
      exact ⟨3,u,he,le_rfl,eq,(fr.trans change).put (init_allow_reg (by decide) (by decide)),
        threads_reg post (by decide),by omega,natPut_here ..⟩)
  obtain ⟨n,t,he,hn,fr,post,_⟩ := work
  exact ⟨n,t,he,by change n ≤ 2+(ids.length-0)*(3+2) at hn; omega,fr,post⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev setBit := Cmd.ifLt (reg 19*reg 17) (reg 14)
  (cfWrite 6 (.bin .pair (reg 16) (reg 19)) 1) .skip
abbrev rowCmd := forUp 19 0 (reg 18) setBit
abbrev bitCell (l b k j : ℕ) := addr 6 l b (Nat.pair k j)
def RowWrite (l b k a : ℕ) := a=19 ∨ ∃ j, a=bitCell l b k j
def OccWrite (l b a : ℕ) := 16 ≤ a ∧ a ≤ 19 ∨ ∃ j, a=addr 6 l b j

theorem row_occ {l b k a} : RowWrite l b k a → OccWrite l b a := by
  rintro (rfl|⟨j,rfl⟩); exact Or.inl (by decide); exact Or.inr ⟨_,rfl⟩
theorem occ_init {l b a} : OccWrite l b a → AlwInit l b a := by
  rintro (h|⟨j,rfl⟩); exact Or.inl (by omega); exact init_allow_cell (by decide) (by decide)
theorem row_reg {l b k r} (h : r < 19) : ¬RowWrite l b k r := by
  rintro (e|⟨j,e⟩); omega
  have := addr_ge 6 l b (Nat.pair k j); change r=addr 6 l b _ at e; omega

theorem row_address {l b i k j} (h : i ≠ k) : ¬ RowWrite l b k (bitCell l b i j) := by
  rintro (e|⟨z,e⟩)
  · have := addr_ge 6 l b (Nat.pair i j); unfold bitCell at e; omega
  · have eq := (addr_eq.mp e).2.2.2
    exact h (Nat.pair_eq_pair.mp eq).1

theorem build_bit_row {R l b ids s k M} (h : CatalogInput R l b ids s)
    (level : s.mem 16 = k) (piece : s.mem 17 = 2^k) (cnt : s.mem 18 = M)
    (bound : k < R ∧ 2^k < R ∧ M < R) :
    BRun R rowCmd s (2+4*M) (fun u =>
      Changes (RowWrite l b k) s u ∧ ∀ j < M, j*2^k < ids.length → u.mem (bitCell l b k j) = 1) := by
  let I := fun i t => Changes (RowWrite l b k) s t ∧ t.mem 19 = i ∧ i ≤ M ∧
    ∀ j < i, j*2^k < ids.length → t.mem (bitCell l b k j) = 1
  have small := h.bound; have fit := h.fits
  have start : I 0 (s.put 19 0) :=
    ⟨(Changes.refl _).put (Or.inl rfl),natPut_here ..,Nat.zero_le _,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  have work := forUp_bounded (R := R) (r := 19) (N := M) (C := 2) (lo := 0) (hi := reg 18)
    (body := setBit) I s (by decide) bound.2.2 (by change 0<R; omega)
    (fun i t ⟨fr,idx,le,_⟩ => by
      have eq := (fr.keep _ (row_reg (by decide : 18<19))).trans cnt
      exact ⟨le,idx,eq,Or.inl (by decide),eq ▸ bound.2.2⟩) start
    (fun i t ⟨fr,idx,_,old⟩ lt => by
      have ht := h.frame (fr.mono (fun _ x => occ_init (row_occ x)))
      have vi : Val R t (reg 19) i := .var (by decide) idx (lt.trans bound.2.2)
      have vk : Val R t (reg 16) k := .var (by decide) ((fr.keep _ (row_reg (by decide))).trans level) bound.1
      have vs : Val R t (reg 17) (2^k) := .var (by decide) ((fr.keep _ (row_reg (by decide))).trans piece) bound.2.1
      have vn : Val R t (reg 14) ids.length := .var (by decide) ht.length (by omega)
      have one : Val R t 1 1 := Val.lit (by omega : 1<R)
      have incKeep (v : NatState) (j) : (v.put 19 (i+1)).mem (bitCell l b k j) = v.mem (bitCell l b k j) :=
        natPut_other _ _ _ _ (by have := addr_ge 6 l b (Nat.pair k j); unfold bitCell; omega)
      by_cases inside : i*2^k < ids.length
      · let u := t.put (bitCell l b k i) 1
        have wr := ht.store 6 (by omega) (vk.bin .pair vi) one
        have he : BEval R setBit t 2 u := (vi.bin .mul vs).yes vn inside wr
        have eq19 : u.mem 19 = i :=
          (natPut_other _ _ _ _ (by have := addr_ge 6 l b (Nat.pair k i); unfold bitCell; omega)).trans idx
        refine ⟨2,u,he,le_rfl,eq19,(fr.put (Or.inr ⟨i,rfl⟩)).put (Or.inl rfl),natPut_here ..,by omega,?_⟩
        intro j hj hj'; rw [incKeep]
        by_cases eq : j=i
        · subst j; exact natPut_here ..
        · rw [show u.mem (bitCell l b k j) = t.mem (bitCell l b k j) from
            natPut_other _ _ _ _ (by simp [bitCell,addr_eq,Nat.pair_eq_pair,eq])]
          exact old j (by omega) hj'
      · have he : BEval R setBit t 1 t := (vi.bin .mul vs).no vn (Nat.le_of_not_gt inside) (.skip _)
        refine ⟨1,t,he,by decide,idx,fr.put (Or.inl rfl),natPut_here ..,by omega,?_⟩
        intro j hj hj'; rw [incKeep]; apply old j _ hj'
        by_contra! hji; have eq : j=i := by omega
        exact inside (eq ▸ hj'))
  obtain ⟨n,t,he,hn,fr,_,_,allBits⟩ := work
  exact ⟨n,t,he,by change n≤2+(M-0)*(2+2) at hn; omega,fr,allBits⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev occBody := cmds [rowCmd,incr 16,.set 17 (2*reg 17),.set 18 (reg 18/2)]
abbrev occCmd := cmds [.set 16 0,.set 17 1,.set 18 (reg 8),.whileLt 0 (reg 18) occBody]

private theorem occurrence_bits {R l b ids s} (h : CatalogInput R l b ids s) :
    BRun R occCmd s (4+16*2^l) (fun u => Changes (OccWrite l b) s u ∧ Bits ids l b (l+1) u) := by
  let I := fun t => Changes (OccWrite l b) s t ∧ ∃ k, k ≤ l+1 ∧ t.mem 16 = k ∧
    t.mem 17 = 2^k ∧ t.mem 18 = 2^l/2^k ∧ Bits ids l b k t
  let pot := fun t : NatState => 1+16*t.mem 18
  have bound := h.bound; have fit := h.fits
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  have two {t : NatState} : Val R t 2 2 := Val.lit (by omega : 2<R)
  let s₁ := s.put 16 0
  let s₂ := s₁.put 17 1
  let s₃ := s₂.put 18 (2^l)
  have st : I s₃ := by
    refine ⟨?_,0,by omega,by simp [s₃,s₂,s₁,NatState.put],by simp [s₃,s₂,NatState.put],by simp [s₃],?_⟩
    · exact (((Changes.refl _).put (Or.inl (by decide))).put (Or.inl (by decide))).put (Or.inl (by decide))
    · intro k hk; omega
  have se : BEval R (.set 18 (reg 8)) s₂ 1 s₃ :=
    (Val.var (by decide : 8<64) (by simpa [s₂,s₁,NatState.put] using h.width) (by omega : 2^l<R)).assign _
  have work := while_bounded (R := R) (a := 0) (b := reg 18) (body := occBody) I pot
    (fun t ⟨_,k,_,_,_,cnt,_⟩ => ⟨zero.small,Or.inl (by decide),cnt ▸ (Nat.div_le_self ..).trans_lt (by omega : 2^l<R)⟩)
    (fun t _ => by dsimp [pot]; omega)
    (fun t ⟨fr,k,le,v16,v17,v18,bits⟩ pos => by
      change 0<t.mem 18 at pos
      have posk : 0 < 2^k := Nat.two_pow_pos _
      have qpos : 0 < 2^l/2^k := v18 ▸ pos
      have size := (Nat.div_pos_iff.mp qpos).2
      have kl := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
      have denom : 2^l/2^k ≤ 2^l := Nat.div_le_self .. 
      have ht := h.frame (fr.mono (fun _ x => occ_init x))
      obtain ⟨n,u,he,hn,fu,row⟩ := build_bit_row ht v16 v17 v18 (by exact ⟨by omega,by omega,by omega⟩)
      have rv16 := (fu.keep _ (row_reg (by decide : 16<19))).trans v16
      have rv17 := (fu.keep _ (row_reg (by decide : 17<19))).trans v17
      have rv18 := (fu.keep _ (row_reg (by decide : 18<19))).trans v18
      let v := u.put 16 (k+1)
      let z := v.put 17 (2^(k+1))
      let last := z.put 18 (2^l / 2^(k+1))
      have inc16 : BEval R (incr 16) u 1 v :=
        ((Val.var (by decide : 16<64) rv16 (by omega : k<R)).bin .add one).assign _
      have v17eq : v.mem 17 = 2^k := by simpa [v,NatState.put] using rv17
      have inc17 : BEval R (.set 17 (2*reg 17)) v 1 z := by
        have wr := (two.bin .mul (Val.var (by decide : 17<64) v17eq (by omega : 2^k<R))).assign 17
        change BEval R (.set 17 (2*reg 17)) v 1 (v.put 17 (2*2^k)) at wr
        simpa [z,pow_succ,Nat.mul_comm] using wr
      have z18 : z.mem 18 = 2^l/2^k := by simpa [z,v,NatState.put] using rv18
      have inc18 : BEval R (.set 18 (reg 18/2)) z 1 last := by
        have wr := ((Val.var (by decide : 18<64) z18 (by omega : 2^l/2^k<R)).bin .div two).assign 18
        change BEval R (.set 18 (reg 18/2)) z 1 (z.put 18 (2^l/2^k/2)) at wr
        simpa only [last,Nat.div_div_eq_div_mul,pow_succ] using wr
      have fin (a : ℕ) (large : 128 ≤ a) : last.mem a = u.mem a := by
        simp [last,z,v,NatState.put,Function.update_of_ne (by omega : a≠16),
          Function.update_of_ne (by omega : a≠17),Function.update_of_ne (by omega : a≠18)]
      have nxt : I last := by
        refine ⟨?_,k+1,by omega,by simp [last,z,v,NatState.put],by simp [last,z,NatState.put],natPut_here ..,?_⟩
        · exact (((fr.trans (fu.mono fun _ x => row_occ x)).put (Or.inl (by decide))).put
            (Or.inl (by decide))).put (Or.inl (by decide))
        · intro i hi r inside
          rw [fin _ (addr_ge ..)]
          by_cases eq : i=k
          · subst i
            have cover := Nat.div_mul_cancel (Nat.pow_dvd_pow 2 kl)
            apply row r _ inside
            apply (Nat.mul_lt_mul_right posk).mp
            rw [cover]; exact inside.trans_le fit
          · rw [fu.keep _ (row_address eq)]; exact bits i (by omega) r inside
      refine ⟨n+(1+(1+(1+0))),last,.seq he (.seq inc16 (.seq inc17 (.seq inc18 (.skip _)))),nxt,?_⟩
      simp only [pot,last,natPut_here,← z18,← Nat.div_div_eq_div_mul, pow_succ] <;> omega)
    s₃ st
  obtain ⟨n,t,he,hn,⟨fr,k,le,_,_,v18,bits⟩,stop⟩ := work
  have zeroQ : 2^l/2^k = 0 := by change t.mem 18 ≤ 0 at stop; omega
  have gt := (Nat.div_eq_zero_iff.mp zeroQ).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos k))
  have eq : k=l+1 := by have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp gt; omega
  refine ⟨1+(1+(1+(n+0))),t,.seq (zero.assign _) (.seq (one.assign _) (.seq se (.seq he (.skip _)))),?_,fr,eq ▸ bits⟩
  simp only [pot,s₃,natPut_here] at hn; omega

theorem initialize_run {R l b ids s} (h : CatalogInput R l b ids s) :
    BRun R initializeCatalog s (6+21*2^l) (fun t =>
      Changes (AlwInit l b) s t ∧ Threads ids l b ids.length t ∧ Bits ids l b (l+1) t) := by
  obtain ⟨i,u,hi,bi,fi,threads⟩ := thread_catalog h
  obtain ⟨j,t,hj,bj,fj,bits⟩ := occurrence_bits (h.frame fi)
  refine ⟨i+j,t,.seq hi hj,by have := h.fits; omega,fi.trans (fj.mono fun _ x => occ_init x),?_,bits⟩
  intro r hr lt
  have keep (f a : ℕ) (low : f<6) : t.mem (addr f l b a) = u.mem (addr f l b a) := by
    apply fj.keep
    rintro (rng|⟨i,eq⟩)
    · have := addr_ge f l b a; omega
    · have := (addr_eq.mp eq).1; omega
  rw [keep 4 _ (by decide),keep 5 _ (by decide)]; exact threads r hr lt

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
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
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


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def numBuckets (n l : ℕ) := (n+2^l-1)/2^l

theorem bucket_valid (n l b : ℕ) : b < numBuckets n l ↔ b*2^l < n := by
  let w := 2^l
  have pos : 0<w := Nat.two_pow_pos _
  change b < (n+w-1)/w ↔ b*w < n
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le pos,Nat.succ_mul]; omega

theorem bucket_bounds (n l : ℕ) : numBuckets n l ≤ n ∧ numBuckets n l * 2^l ≤ n + 2^l := by
  have pos := Nat.two_pow_pos l
  have le := Nat.div_mul_le_self (n+2^l-1) (2^l)
  change numBuckets n l * 2^l ≤ n+2^l-1 at le
  refine ⟨?_,by omega⟩
  by_contra! h
  have gt := (bucket_valid n l n).mp h
  have ne := Nat.le_mul_of_pos_right n pos
  omega

def LevelWrite (l a : ℕ) := a=5 ∨ 13 ≤ a ∧ a ≤ 20 ∨ a=22 ∨
  (∃ j, a=cell 19 j) ∨ ∃ f b j, 3 ≤ f ∧ f ≤ 6 ∧ a=addr f l b j

theorem level_reg {l r : ℕ} (h : r<128) (h5 : r≠5) (hm : r<13 ∨ 20<r) (h22 : r≠22) : ¬LevelWrite l r := by
  rintro (eq|mid|eq|⟨j,eq⟩|⟨f,b,j,_,_,eq⟩) <;> first | omega | skip
  · have := addr_ge 19 0 0 j; unfold cell at eq; omega
  · have := addr_ge f l b j; omega

theorem level_field {l f k b j} (h19 : f≠19) (h : f < 3 ∨ 6 < f ∨ k≠l) : ¬LevelWrite l (addr f k b j) := by
  rintro (eq|mid|eq|⟨a,eq⟩|⟨g,c,a,lo,hi,eq⟩)
  all_goals first | (have := addr_ge f k b j; omega) | skip
  · exact h19 (addr_eq.mp eq).1
  · obtain ⟨rfl,rfl,_,_⟩ := addr_eq.mp eq; omega

theorem order_frame {pts s t l} (h : OrderedXY pts s) (fr : Changes (LevelWrite l) s t) : OrderedXY pts t := by
  obtain ⟨size,f,inp,out,coords,primary,yranks⟩ := h
  have four := fr.keep _ (level_reg (by decide : 4<128) (by decide) (by decide) (by decide))
  have seven := fr.keep _ (level_reg (by decide : 7<128) (by decide) (by decide) (by decide))
  refine ⟨four.trans size,seven ▸ f,fr.input.trans inp,fr.output.trans out,?_,?_,?_⟩
  · intro j hj
    rw [fr.keep _ (level_field (by decide : 0≠19) (Or.inl (by decide))),fr.keep _ (level_field (by decide : 1≠19) (Or.inl (by decide)))]
    exact coords j hj
  · intro r j hj
    rw [fr.keep _ (level_field (by decide : 2≠19) (Or.inl (by decide))),
      fr.keep _ (level_field (by decide : 16≠19) (Or.inr (Or.inl (by decide))))]
    exact primary r j hj
  · intro r j hj; rw [seven,fr.keep _ (level_field (by omega) (Or.inr (Or.inl (by omega))))]
    exact yranks r j hj

def Slice (pts : Points) (l b i : ℕ) :=
  ((Radix.yStream pts).take i).filter (fun x => decide (Radix.bucketID pts l x = b))

@[simp] theorem stream_size (pts : Points) : (Radix.yStream pts).length = pts.length := by simp [Radix.yStream,Radix.byKey]

theorem slice_step {pts l b i} (h : i < pts.length) :
    Slice pts l b (i+1) = Slice pts l b i ++
      (if Radix.bucketID pts l ((Radix.yStream pts)[i]'(by simpa using h)) = b
       then [(Radix.yStream pts)[i]'(by simpa using h)] else []) := by
  have hi : i < (Radix.yStream pts).length := by simpa using h
  rw [Slice, List.take_succ_eq_append_getElem hi, List.filter_append]
  split <;> simp [Slice, *]

def ScatterCells (pts : Points) (l i : ℕ) (s : NatState) : Prop :=
  ∀ b < numBuckets pts.length l,
    s.mem (cell 19 b) = (Slice pts l b i).length ∧
    ∀ j (hj : j < (Slice pts l b i).length), s.mem (addr 3 l b j) = (Slice pts l b i)[j]

def ScatterWrite (l a : ℕ) := a=5 ∨ a=13 ∨ a=15 ∨ a=20 ∨ (∃ j, a=cell 19 j) ∨ ∃ b j, a=addr 3 l b j

theorem scatter_level {l a} : ScatterWrite l a → LevelWrite l a := by
  rintro (rfl|rfl|rfl|rfl|cnt|⟨b,j,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inr (Or.inl cnt)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨3,b,j,by decide,by decide,rfl⟩)))

theorem scatter_Ctr {l b} : ScatterWrite l (cell 19 b) := by simp [ScatterWrite]
theorem scatter_Slot {l b j} : ScatterWrite l (addr 3 l b j) := by simp [ScatterWrite]

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

@[simp] theorem regHeap (s : NatState) (p v f l b j : ℕ) (hp : p < 64) :
    (s.put p v).mem (addr f l b j) = s.mem (addr f l b j) :=
  natPut_other _ _ _ _ (by have := addr_ge f l b j; omega)
@[simp] theorem heapReg (s : NatState) (p v f l b j : ℕ) (hp : p < 64) :
    (s.put (addr f l b j) v).mem p = s.mem p :=
  natPut_other _ _ _ _ (by have := addr_ge f l b j; omega)
@[simp] theorem heapOther (s : NatState) (p q f g l b j k v : ℕ)
    (diff : addr f l b j ≠ addr g p q k) :
    (s.put (addr f l b j) v).mem (addr g p q k) = s.mem (addr g p q k) :=
  natPut_other _ _ _ _ (Ne.symm diff)

private abbrev scatterState (s : NatState) (r b d l x : ℕ) :=
  ((((s.put 20 r).put 13 b).put 15 d).put (addr 3 l b d) x).put (cell 19 b) (d+1)

private theorem update_slices {pts l i s} (pre : ScatterCells pts l i s) (hi : i<pts.length)
    (x : ℕ) (hx : (Radix.yStream pts)[i]? = some x) :
    let b := Radix.bucketID pts l x
    let r := (xOrder pts).idxOf x
    let d := (Slice pts l b i).length
    ScatterCells pts l (i+1) (scatterState s r b d l x) := by
  let b := Radix.bucketID pts l x
  let r := (xOrder pts).idxOf x
  let d := (Slice pts l b i).length
  have eqx : (Radix.yStream pts)[i]'(by simpa using hi) = x := (List.getElem?_eq_some_iff.mp hx).2
  change ScatterCells pts l (i+1) (scatterState s r b d l x)
  intro a ha
  have eq := slice_step (l := l) (b := a) hi
  rw [eqx] at eq
  have old := pre a ha
  by_cases same : a=b
  · subst a
    have grow : Slice pts l b (i+1) = Slice pts l b i ++ [x] := by simpa [b] using eq
    constructor
    · rw [grow]; simp [scatterState,d,b]
    · intro j hj
      have jlim : j < (Slice pts l b i ++ [x]).length := grow ▸ hj
      simp only [grow]
      by_cases was : j < d
      · rw [List.getElem_append_left was]
        have ne : d≠j := Nat.ne_of_gt was
        simpa [scatterState,cell,addr_eq,b,d,show (Slice pts l b i).length ≠ j from ne] using old.2 j was
      · have js : j=d := by simp [d] at jlim; dsimp [d] at was ⊢; omega
        subst j; simp [scatterState,cell,addr_eq,d,b]
  · have unchanged : Slice pts l a (i+1) = Slice pts l a i := by
      simpa [show Radix.bucketID pts l x ≠ a from Ne.symm same] using eq
    constructor
    · rw [unchanged]
      simpa [scatterState,cell,addr_eq,b,show Radix.bucketID pts l x ≠ a from Ne.symm same] using old.1
    · intro j hj
      simp only [unchanged]
      simpa [scatterState,cell,addr_eq,b,show Radix.bucketID pts l x ≠ a from Ne.symm same] using old.2 j (unchanged ▸ hj)

theorem scatter_item {σ l pts i s} (hw : BoundedWords (pointWords pts) σ) (o : OrderedXY pts s)
    (hl : s.mem 12 = l) (w : s.mem 8 = 2^l) (bounds : 2^l < cap σ ∧ l < cap σ)
    (ctr : s.mem 5 = i) (hi : i < pts.length) (pre : ScatterCells pts l i s) :
    ∃ t, BEval (cap σ) scatterPoint s 5 t ∧ Changes (ScatterWrite l) s t ∧ t.mem 5=i ∧
      ScatterCells pts l (i+1) t := by
  have is : i < (Radix.yStream pts).length := by simpa using hi
  let x := (Radix.yStream pts)[i]
  let r := (xOrder pts).idxOf x
  let b := Radix.bucketID pts l x
  let d := (Slice pts l b i).length
  have hx : (Radix.yStream pts)[i]? = some x := List.getElem?_eq_getElem is
  have xm : x ∈ xOrder pts := List.mem_mergeSort.mp (List.getElem_mem is)
  have xr : x < pts.length := xOrder_ids.mp xm
  have rr : r < pts.length := by simpa [r] using List.idxOf_lt_length_of_mem xm
  have xlookup : (xOrder pts)[r]? = some x := by simp [r,xm]
  have bb : b < numBuckets pts.length l := by
    apply (bucket_valid ..).mpr
    exact (Nat.div_mul_le_self r (2^l)).trans_lt rr
  have dd : d ≤ i := by
    have h := List.length_filter_le (fun z => decide (Radix.bucketID pts l z = b)) ((Radix.yStream pts).take i)
    simp [Slice,d] at h ⊢; omega
  have size := (words_point_le hw).1; have base := cap_ge σ; have capS := cap_gt_sigma σ
  have bs := (bucket_bounds pts.length l).1
  obtain ⟨_,fb,_,_,_,xranks,yranks⟩ := o
  let u := s.put 20 r
  let v := u.put 13 b
  let z := v.put 15 d
  let q := z.put (addr 3 l b d) x
  let t := q.put (cell 19 b) (d+1)
  have vs : Val (cap σ) s (reg 5) i := .var (by decide) ctr (by omega)
  have a : BEval (cap σ) (.set 20 (arr (reg 7) (reg 5))) s 1 u :=
    (arrayVal (.var (by decide) rfl (by omega : s.mem 7 < cap σ)) vs base (yranks i x hx) (by omega : r<cap σ)).assign _
  have ru : Val (cap σ) u (reg 20) r := .var (by decide) (natPut_here ..) (by omega)
  have wu : Val (cap σ) u (reg 8) (2^l) := .var (by decide) (by simpa [u,NatState.put] using w) bounds.1
  have c : BEval (cap σ) (.set 13 (reg 20/reg 8)) u 1 v := (ru.bin .div wu).assign _
  have bv : Val (cap σ) v (reg 13) b := .var (by decide) (natPut_here ..) (by omega)
  have read : v.mem (cell 19 b) = d := by simpa [v,u] using (pre b bb).1
  have e : BEval (cap σ) (.set 15 (arr 19 (reg 13))) v 1 z :=
    (arrayVal (.lit (by omega : 19<cap σ)) bv base read (by omega)).assign _
  have lz : Val (cap σ) z (reg 12) l := .var (by decide) (by simpa [z,v,u,NatState.put] using hl) bounds.2
  have bz : Val (cap σ) z (reg 13) b := .var (by decide) (by simp [z,v,NatState.put]) (by omega)
  have dz : Val (cap σ) z (reg 15) d := .var (by decide) (natPut_here ..) (by omega)
  have rz : Val (cap σ) z (reg 20) r := .var (by decide) (by simp [z,v,u,NatState.put]) (by omega)
  have xv := arrayVal (Val.lit (by omega : 16<cap σ)) rz base
    (by simpa [z,v,u] using (xranks r x xlookup).2 : z.mem (cell 16 r)=x) (by omega)
  have hslot : BEval (cap σ) (setTable 3 (reg 12) (reg 13) (reg 15) (arr 16 (reg 20))) z 1 q :=
    (Val.addr base (.lit (by omega : 3<cap σ)) lz bz dz).store xv (addr_external ..)
  have bq : Val (cap σ) q (reg 13) b := .var (by decide) (by simpa [q,Expr.eval] using bz.eval) (by omega)
  have dq : Val (cap σ) q (reg 15) d := .var (by decide) (by simpa [q,Expr.eval] using dz.eval) (by omega)
  have hcnt : BEval (cap σ) (putArr 19 (reg 13) (reg 15+1)) q 1 t :=
    arrayStore (.lit (by omega : 19<cap σ)) bq (dq.bin .add (.lit (by omega : 1<cap σ))) base
  refine ⟨t,.seq a (.seq c (.seq e (.seq hslot (.seq hcnt (.skip _))))),?_,?_,update_slices pre hi x hx⟩
  · apply Changes.put _ scatter_Ctr; apply Changes.put _ scatter_Slot
    apply Changes.put _ (by simp [ScatterWrite]); apply Changes.put _ (by simp [ScatterWrite])
    exact (Changes.refl _).put (by simp [ScatterWrite])
  · have eq : z.mem 5=i := by simpa [z,v,u,NatState.put] using ctr
    simpa [t,q] using eq

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev resetCounts := forUp 13 0 (reg 22) (putArr 19 (reg 13) 0)
abbrev fillBuckets := forUp 5 0 (reg 4) scatterPoint

theorem scatter_reg {l r : ℕ} (h : r<128) (h5 : r≠5) (ha : r≠13) (hb : r≠15) (hc : r≠20) :
    ¬ ScatterWrite l r := by
  rintro (eq|eq|eq|eq|⟨j,eq⟩|⟨b,j,eq⟩) <;> first | omega | skip
  · have := addr_ge 19 0 0 j; unfold cell at eq; omega
  · have := addr_ge 3 l b j; omega

theorem reset_counts {R pts l s} (size : s.mem 22 = numBuckets pts.length l) (base : 128<R)
    (small : numBuckets pts.length l < R) :
    BRun R resetCounts s (2+3*numBuckets pts.length l) (fun u =>
      Changes (ScatterWrite l) s u ∧ ScatterCells pts l 0 u) := by
  let M := numBuckets pts.length l
  let I := fun i t => Changes (ScatterWrite l) s t ∧ t.mem 13=i ∧ i≤M ∧
    ∀ j < i, t.mem (cell 19 j)=0
  have work := forUp_bounded (R := R) (r := 13) (N := M) (C := 1) (lo := 0) (hi := reg 22)
    (body := putArr 19 (reg 13) 0) I s (by decide) small (by change 0<R; omega)
    (fun i t ⟨fr,idx,le,_⟩ => by
      have eq := (fr.keep _ (scatter_reg (by decide : 22<128) (by decide) (by decide) (by decide) (by decide))).trans size
      exact ⟨le,idx,eq,Or.inl (by decide),eq ▸ small⟩)
    (by refine ⟨(Changes.refl _).put (by simp [ScatterWrite]),natPut_here ..,Nat.zero_le _,?_⟩
        intro j hj; change j<0 at hj; omega)
    (fun i t ⟨fr,idx,_,old⟩ lt => by
      have wr := arrayStore (Val.lit (by omega : 19<R)) (Val.var (by decide : 13<64) idx (lt.trans small))
        (Val.lit (by omega : 0<R)) base
      refine ⟨1,_,wr,le_rfl,by simpa using idx,(fr.put scatter_Ctr).put (by simp [ScatterWrite]),natPut_here ..,by omega,?_⟩
      intro j hj
      by_cases eq : j=i
      · subst j; simp
      · simpa [cell,addr_eq,Ne.symm eq] using old j (by omega))
  obtain ⟨k,t,he,hk,fr,_,_,allZero⟩ := work
  refine ⟨k,t,he,by change k≤2+(M-0)*(1+2) at hk; dsimp [M] at hk; omega,fr,?_⟩
  intro b hb
  simp [Slice,allZero b hb]

theorem distribute {σ pts l s} (hw : BoundedWords (pointWords pts) σ) (o : OrderedXY pts s)
    (level : s.mem 12 = l) (w : s.mem 8 = 2^l) (bound : 2^l < cap σ ∧ l < cap σ)
    (initial : ScatterCells pts l 0 s) :
    BRun (cap σ) fillBuckets s (2+7*pts.length) (fun t =>
      Changes (ScatterWrite l) s t ∧ ScatterCells pts l pts.length t) := by
  let I := fun i t => Changes (ScatterWrite l) s t ∧ t.mem 5 = i ∧ i ≤ pts.length ∧ ScatterCells pts l i t
  have keep5 {i t} (p : ScatterCells pts l i t) (v) : ScatterCells pts l i (t.put 5 v) := by
    intro b hb; obtain ⟨ct,all⟩ := p b hb
    exact ⟨by simpa using ct,fun j hj => by simpa using all j hj⟩
  have size := (words_point_le hw).1.trans_lt (cap_gt_sigma σ)
  have work := forUp_bounded (R := cap σ) (r := 5) (N := pts.length) (C := 5) (lo := 0) (hi := reg 4)
    (body := scatterPoint) I s (by decide) size (by change 0<cap σ; omega)
    (fun i t ⟨fr,idx,le,_⟩ => by
      have ord := order_frame o (fr.mono (fun _ x => scatter_level x))
      exact ⟨le,idx,ord.1,Or.inl (by decide),ord.1 ▸ size⟩)
    ⟨(Changes.refl s).put (Or.inl rfl),natPut_here ..,Nat.zero_le _,keep5 initial _⟩
    (fun i t ⟨fr,idx,_,cells⟩ inside => by
      have ord := order_frame o (fr.mono (fun _ x => scatter_level x))
      have lvl := (fr.keep _ (scatter_reg (by decide : 12<128) (by decide) (by decide) (by decide) (by decide))).trans level
      have width := (fr.keep _ (scatter_reg (by decide : 8<128) (by decide) (by decide) (by decide) (by decide))).trans w
      obtain ⟨v,he,fv,eq,p⟩ := scatter_item hw ord lvl width bound idx inside cells
      exact ⟨5,v,he,le_rfl,eq,(fr.trans fv).put (Or.inl rfl),natPut_here ..,by omega,keep5 p _⟩)
  obtain ⟨n,t,he,hn,fr,_,_,post⟩ := work
  exact ⟨n,t,he,by change n≤2+(pts.length-0)*(5+2) at hn; omega,fr,post⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev bucketIds (pts : Points) (l b : ℕ) :=
  (Radix.yStream pts).filter (fun x => decide (Radix.bucketID pts l x = b))

theorem slice_full (pts : Points) (l b : ℕ) : Slice pts l b pts.length = bucketIds pts l b := by
  simp [Slice,List.take_of_length_le (l := Radix.yStream pts) (by simp : (Radix.yStream pts).length ≤ pts.length)]

abbrev finishNode := cmds [.set 14 (arr 19 (reg 13)),initializeCatalog]
def AllNodeWrite (l a : ℕ) := 13≤a ∧ a≤19 ∨ ∃ f b j, 4≤f ∧ f≤6 ∧ a=addr f l b j

theorem node_level {l a} : AllNodeWrite l a → LevelWrite l a := by
  rintro (rng|⟨f,b,j,lo,hi,rfl⟩)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f,b,j,by omega,hi,rfl⟩)))
theorem init_node {l b a} : AlwInit l b a → AllNodeWrite l a := by
  rintro (rng|⟨f,j,lo,hi,rfl⟩)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨f,b,j,lo,hi,rfl⟩

theorem nodes_safe_reg {l r} (h : r<128) (out : r<13 ∨ 19<r) : ¬AllNodeWrite l r := by
  rintro (rng|⟨f,b,j,_,_,eq⟩)
  · omega
  · have := addr_ge f l b j; omega

theorem nodes_safe_field {l f k b j} (out : f<4 ∨ 6<f) : ¬ AllNodeWrite l (addr f k b j) := by
  rintro (rng|⟨g,c,z,lo,hi,eq⟩)
  · have := addr_ge f k b j; omega
  · have := (addr_eq.mp eq).1; omega

def NodeReady (pts : Points) (l b : ℕ) (s : NatState) : Prop :=
  let ids := bucketIds pts l b
  (∀ j (h : j < ids.length), s.mem (addr 3 l b j) = ids[j]) ∧ Threads ids l b ids.length s ∧ Bits ids l b (l+1) s

theorem node_ready_congr {pts l b s t} (p : NodeReady pts l b s)
    (keep : ∀ f j, 3≤f → f≤6 → t.mem (addr f l b j) = s.mem (addr f l b j)) : NodeReady pts l b t := by
  obtain ⟨slots,thr,bits⟩ := p
  refine ⟨fun j hj => (keep 3 j (by decide) (by decide)).trans (slots j hj),?_,?_⟩
  · intro j hj lim; rw [keep 4 _ (by decide) (by decide),keep 5 _ (by decide) (by decide)]; exact thr j hj lim
  · intro k hk r inside; rw [keep 6 _ (by decide) (by decide)]; exact bits k hk r inside

theorem node_ready_put {pts l b s r v} (p : NodeReady pts l b s) (h : r<64) :
    NodeReady pts l b (s.put r v) := node_ready_congr p fun f j _ _ => regHeap _ _ _ _ _ _ _ h

theorem initialize_nodes {pts σ l s} (hw : BoundedWords (pointWords pts) σ) (level : s.mem 12 = l)
    (width : s.mem 8 = 2^l) (num : s.mem 22 = numBuckets pts.length l)
    (bounds : 2*2^l+l+pts.length+130 < cap σ) (cells : ScatterCells pts l pts.length s) :
    BRun (cap σ) (forUp 13 0 (reg 22) finishNode) s (2+numBuckets pts.length l*(9+21*2^l))
      (fun t => Changes (AllNodeWrite l) s t ∧ ∀ b < numBuckets pts.length l, NodeReady pts l b t) := by
  let M := numBuckets pts.length l
  let I := fun i t => Changes (AllNodeWrite l) s t ∧ t.mem 13=i ∧ i≤M ∧ ∀ a < i, NodeReady pts l a t
  have size := (words_point_le hw).1; have base := cap_ge σ; have capS := cap_gt_sigma σ
  have msmall : M < cap σ := (bucket_bounds ..).1.trans_lt (size.trans_lt capS)
  have work := forUp_bounded (R := cap σ) (r := 13) (N := M) (C := 7+21*2^l) (lo := 0) (hi := reg 22)
    (body := finishNode) I s (by decide) msmall (by change 0<cap σ; omega)
    (fun i t ⟨fr,idx,le,_⟩ => by
      have eq := (fr.keep _ (nodes_safe_reg (by decide : 22<128) (by decide))).trans num
      exact ⟨le,idx,eq,Or.inl (by decide),eq ▸ msmall⟩)
    (by refine ⟨(Changes.refl _).put (Or.inl (by decide)),natPut_here ..,Nat.zero_le _,?_⟩
        intro a ha; change a<0 at ha; omega)
    (fun i t ⟨fr,idx,_,old⟩ lt => by
      let ids := bucketIds pts l i
      let u := t.put 14 ids.length
      have capI := lt.trans msmall
      have ilt := lt.trans_le (bucket_bounds ..).1
      have cat : ids = catalog pts l i := radix_bucket_correct ..
      have fit : ids.length ≤ 2^l := by rw [cat,catalog_length]; exact min_le_left .. 
      obtain ⟨cnt,data⟩ := cells i lt
      simp only [slice_full] at cnt data
      have ct := (fr.keep _ (nodes_safe_field (l := l) (Or.inr (by decide : 6<19)))).trans cnt
      have val := arrayVal (Val.lit (by omega : 19<cap σ)) (Val.var (by decide : 13<64) idx capI)
        base ct (by change ids.length<cap σ; omega)
      have hd : CatalogInput (cap σ) l i ids u := by
        refine ⟨?_,?_,natPut_here ..,?_,fit,by omega,?_,cat ▸ catalog_nodup pts l i,?_⟩
        · simpa [u,NatState.put] using (fr.keep 12 (nodes_safe_reg (by decide) (by decide))).trans level
        · simpa [u,NatState.put] using idx
        · simpa [u,NatState.put] using (fr.keep 8 (nodes_safe_reg (by decide) (by decide))).trans width
        · intro x hx; have hh := catalog_mem_lt (cat ▸ hx); omega
        · intro j hj
          simpa [u] using (fr.keep _ (nodes_safe_field (Or.inl (by decide : 3<4)))).trans (data j hj)
      obtain ⟨n,v,he,hn,fv,threads,bits⟩ := initialize_run hd
      have eq13 : v.mem 13=i := (fv.keep _ (init_reg (by decide))).trans hd.block
      refine ⟨1+(n+0),v,.seq (val.assign _) (.seq he (.skip _)),by omega,eq13,
        ((fr.put (Or.inl (by decide))).trans (fv.mono fun _ x => init_node x)).put (Or.inl (by decide)),
        natPut_here ..,by omega,?_⟩
      intro a ha; apply node_ready_put (r := 13) _ (by decide)
      by_cases eq : a=i
      · subst a; exact ⟨(hd.frame fv).slots,threads,bits⟩
      · apply node_ready_congr (old a (by omega))
        intro f j _ _
        have keep : ¬ AlwInit l i (addr f l a j) := by
          rintro (rng|⟨g,z,_,_,same⟩)
          · have := addr_ge f l a j; omega
          · exact eq (addr_eq.mp same).2.2.1
        exact (fv.keep _ keep).trans (regHeap _ _ _ _ _ _ _ (by decide)))
  obtain ⟨n,t,he,hn,fr,_,_,ready⟩ := work
  refine ⟨n,t,he,?_,fr,ready⟩
  change n≤2+(M-0)*((7+21*2^l)+2) at hn
  simpa only [M,Nat.sub_zero,show 7+21*2^l+2=9+21*2^l by omega] using hn

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem level_run {pts σ s l} (hw : BoundedWords (pointWords pts) σ) (o : OrderedXY pts s)
    (level : s.mem 12 = l) (width : s.mem 8 = 2^l) (budget : 2^l ≤ 2*(pts.length+1)) :
    BRun (cap σ) buildRadixLevel s (90*(pts.length+1)) (fun t =>
      Changes (LevelWrite l) s t ∧ ∀ b < numBuckets pts.length l, NodeReady pts l b t) := by
  let M := numBuckets pts.length l
  let u := s.put 22 M
  have capS := cap_gt_sigma σ; have base := cap_ge σ; have cl := cap_linear σ; have size := (words_point_le hw).1
  have pos := Nat.lt_two_pow_self (n := l)
  have bound : 2*2^l+l+pts.length+130 < cap σ := by omega
  have vn : Val (cap σ) s (reg 4) pts.length := .var (by decide) o.1 (by omega)
  have vw : Val (cap σ) s (reg 8) (2^l) := .var (by decide) width (by omega)
  have one : Val (cap σ) s 1 1 := Val.lit (by omega : 1<cap σ)
  have assign : BEval (cap σ) (.set 22 ((reg 4+reg 8-1)/reg 8)) s 1 u :=
    ((((vn.bin .add vw).bin .sub one).bin .div vw).assign 22)
  have fu : Changes (LevelWrite l) s u := (Changes.refl _).put (by simp [LevelWrite])
  obtain ⟨mb,mbw⟩ := bucket_bounds pts.length l
  obtain ⟨i,t,hi,bi,fi,cells⟩ := reset_counts (pts := pts) (l := l) (s := u) (natPut_here ..) base (mb.trans_lt (size.trans_lt capS))
  have ft := fu.trans (fi.mono fun _ x => scatter_level x)
  have lev := (ft.keep _ (level_reg (by decide : 12<128) (by decide) (by decide) (by decide))).trans level
  have wid := (ft.keep _ (level_reg (by decide : 8<128) (by decide) (by decide) (by decide))).trans width
  obtain ⟨j,v,hj,bj,fj,slots⟩ := distribute hw (order_frame o ft) lev wid (by exact ⟨by omega,by omega⟩) cells
  have fv := ft.trans (fj.mono fun _ x => scatter_level x)
  have lv := (fv.keep _ (level_reg (by decide : 12<128) (by decide) (by decide) (by decide))).trans level
  have wv := (fv.keep _ (level_reg (by decide : 8<128) (by decide) (by decide) (by decide))).trans width
  have vs := ((fi.trans fj).keep _ (scatter_reg (by decide : 22<128) (by decide) (by decide) (by decide) (by decide))).trans (natPut_here ..)
  obtain ⟨k,z,hk,bk,fk,ready⟩ := initialize_nodes hw lv wv vs bound slots
  refine ⟨1+(i+(j+(k+0))),z,.seq assign (.seq hi (.seq hj (.seq hk (.skip _)))),?_,
    fv.trans (fk.mono fun _ x => node_level x),ready⟩
  have bk' : k ≤ 2+9*numBuckets pts.length l+21*(numBuckets pts.length l*2^l) := by
    calc _ ≤ _ := bk
         _ = _ := by ring
  omega

private abbrev radixAdvance := Cmd.ifLt (reg 8) (reg 4) (cmds [.set 8 (2*reg 8),incr 12]) (.set 21 0)
private abbrev radixLoop := Cmd.whileLt 0 (reg 21) (cmds [buildRadixLevel,radixAdvance])

private theorem phase_reg {pts s r v} (h : OrderedXY pts s) (hr : r < 64) (h4 : r≠4) (h7 : r≠7) :
    OrderedXY pts (s.put r v) := by
  obtain ⟨num,f,inp,out,coords,primary,yranks⟩ := h
  have h₇ := natPut_other s r 7 v (Ne.symm h7)
  refine ⟨(natPut_other _ _ _ _ (Ne.symm h4)).trans num,h₇ ▸ f,inp,out,?_,?_,?_⟩
  · intro j hj; simpa [regHeap,hr] using coords j hj
  · intro j x hx; simpa [regHeap,hr] using primary j x hx
  · intro j x hx; rw [h₇,regHeap _ _ _ _ _ _ _ hr]; exact yranks j x hx

private theorem level_loop {pts σ s l} (hw : BoundedWords (pointWords pts) σ) (o : OrderedXY pts s)
    (level : s.mem 12 = l) (width : s.mem 8 = 2^l) (go : s.mem 21 = 1)
    (bounds : 2^l ≤ 2*(pts.length+1)) (hl : l ≤ height pts.length)
    (older : ∀ k < l, ∀ b < numBuckets pts.length k, NodeReady pts k b s) :
    BRun (cap σ) radixLoop s (1+(height pts.length+1-l)*(95*(pts.length+1)))
      (fun t => OrderedXY pts t ∧ ∀ k ≤ height pts.length, ∀ b < numBuckets pts.length k, NodeReady pts k b t) := by
  have size := (words_point_le hw).1; have base := cap_linear σ
  have vl : Val (cap σ) s (reg 21) 1 := .var (by decide) go (by omega)
  have zero {t : NatState} : Val (cap σ) t 0 0 := Val.lit (by omega : 0<cap σ)
  obtain ⟨n,t,he,hn,ft,rows⟩ := level_run hw o level width bounds
  have ot := order_frame o ft
  have keep : ∀ k ≤ l, ∀ b < numBuckets pts.length k, NodeReady pts k b t := by
    intro k le b hb
    by_cases same : k=l
    · subst k; exact rows b hb
    · exact node_ready_congr (older k (by omega) b hb) (fun f j _ _ => ft.keep _ (level_field (by omega) (Or.inr (Or.inr same))))
  have vt8 := (ft.keep _ (level_reg (by decide : 8<128) (by decide) (by decide) (by decide))).trans width
  have vt12 := (ft.keep _ (level_reg (by decide : 12<128) (by decide) (by decide) (by decide))).trans level
  have vt21 := (ft.keep _ (level_reg (by decide : 21<128) (by decide) (by decide) (by decide))).trans go
  have vw : Val (cap σ) t (reg 8) (2^l) := .var (by decide) vt8 (by omega)
  have vn : Val (cap σ) t (reg 4) pts.length := .var (by decide) ot.1 (by omega)
  have guard : (0 : Expr).small (cap σ) s.mem ∧ (reg 21).small (cap σ) s.mem := ⟨zero.small,vl.small⟩
  have pos : (0 : Expr).eval s.mem < (reg 21).eval s.mem := by change 0<s.mem 21; omega
  by_cases lt : 2^l < pts.length
  · let u := t.put 8 (2^(l+1))
    let v := u.put 12 (l+1)
    have less : l < height pts.length := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (lt.trans_le (le_max_right ..))
    have wr8 : BEval (cap σ) (.set 8 (2*reg 8)) t 1 u := by
      have hh := ((Val.lit (by omega : 2<cap σ)).bin .mul vw).assign 8
      change BEval (cap σ) (.set 8 (2*reg 8)) t 1 (t.put 8 (2*2^l)) at hh
      simpa [u,pow_succ,Nat.mul_comm] using hh
    have low := Nat.lt_two_pow_self (n := l)
    have uv : Val (cap σ) u (reg 12) l := .var (by decide) (by simpa [u,NatState.put] using vt12) (by omega)
    have wr12 : BEval (cap σ) (incr 12) u 1 v := (uv.bin .add (Val.lit (by omega : 1<cap σ))).assign _
    have advance : BEval (cap σ) radixAdvance t 3 v := vw.yes vn lt (.seq wr8 (.seq wr12 (.skip _)))
    have hh : OrderedXY pts v := phase_reg (phase_reg ot (r := 8) (by decide) (by decide) (by decide)) (r := 12) (by decide) (by decide) (by decide)
    obtain ⟨j,z,hj,bj,post⟩ := level_loop (l := l+1) (s := v) hw hh (natPut_here ..)
      (by simp [u,v,NatState.put]) (by simpa [v,u,NatState.put] using vt21) (by rw [pow_succ]; omega)
      less (fun k hk b hb => node_ready_put (node_ready_put (keep k (by omega) b hb) (by decide)) (by decide))
    refine ⟨1+(n+(3+0))+j,z,.more guard pos (.seq he (.seq advance (.skip _))) hj,?_,post⟩
    rw [show height pts.length+1-l = (height pts.length+1-(l+1))+1 by omega,Nat.add_mul,one_mul]; omega
  · have eq : l=height pts.length := by
      apply Nat.le_antisymm hl
      apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
      exact max_le (Nat.two_pow_pos _) (Nat.le_of_not_gt lt)
    let u := t.put 21 0
    have advance : BEval (cap σ) radixAdvance t 2 u := vw.no vn (Nat.le_of_not_gt lt) (zero.assign _)
    have stop : BEval (cap σ) radixLoop u 1 u :=
      .stop ⟨zero.small,Or.inl (by decide),by change u.mem 21<cap σ; simp [u]; omega⟩ (by change u.mem 21 ≤ 0; simp [u])
    refine ⟨1+(n+(2+0))+1,u,.more guard pos (.seq he (.seq advance (.skip _))) stop,?_,
      phase_reg ot (by decide) (by decide) (by decide),fun k hk b hb => node_ready_put (keep k (eq ▸ hk) b hb) (by decide)⟩
    rw [eq]; simp; omega
termination_by height pts.length-l
decreasing_by omega

theorem distribute_all_catalogs : BucketTrace := by
  refine ⟨100,?_⟩
  intro pts σ hw s o
  have base := cap_ge σ
  let u := s.put 8 1
  let t := u.put 12 0
  let v := t.put 21 1
  have hv : OrderedXY pts v := phase_reg (phase_reg (phase_reg o (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨n,z,he,hn,oz,ready⟩ := level_loop (s := v) (l := 0) hw hv (by simp [v,t,NatState.put])
    (by simp [v,t,u,NatState.put]) (natPut_here ..) (by simp only [pow_zero]; omega) (Nat.zero_le _)
    (fun k hk => (Nat.not_lt_zero k hk).elim)
  have one {s : NatState} : Val (cap σ) s 1 1 := Val.lit (by omega : 1<cap σ)
  have zero {s : NatState} : Val (cap σ) s 0 0 := Val.lit (by omega : 0<cap σ)
  refine ⟨1+(1+(1+(n+0))),z,.seq (one.assign _) (.seq (zero.assign _) (.seq (one.assign _) (.seq he (.skip _)))),
    ?_,oz.2.2.1,oz.1,oz.2.2.2.2.1,fun r i hx => (oz.2.2.2.2.2.1 r i hx).1,?_⟩
  · simp only [Nat.sub_zero] at hn
    unfold H; nlinarith [Nat.zero_le (height pts.length*pts.length)]
  · intro l hl b inside
    obtain ⟨slots,threads,bits⟩ := ready l hl b ((bucket_valid ..).mpr inside)
    refine ⟨?_,fun k hk => bits k (by omega)⟩
    intro j i hi
    obtain ⟨bound,val⟩ := List.getElem?_eq_some_iff.mp hi
    have hh := threads j bound bound
    exact ⟨(slots j bound).trans val,val ▸ hh⟩

end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : BucketTrace := by
  exact distribute_all_catalogs
